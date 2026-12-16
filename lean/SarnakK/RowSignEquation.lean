module

public import SarnakK.RowSignDefect
public import SarnakK.RowSignIterate

/-!
# Passing the corrected polynomial comparisons to the terminal matrix rows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}

def EdgeBook.extendD (W : EdgeBook e r I P) (x q y p : 𝓞 K) : Poly :=
  if h : x ∈ I ∧ q ∈ P ∧ y ∈ I ∧ p ∈ P then
    W.D ((⟨x,h.1⟩,⟨q,h.2.1⟩),(⟨y,h.2.2.1⟩,⟨p,h.2.2.2⟩)) else 0

theorem EdgeBook.at_arc (W : EdgeBook e r I P) (x y : ↥I) (p q : ↥P) :
    W.extendD x.val q.val y.val p.val = W.D ((x,q),(y,p)) := by
  rw [extendD,dite_eq_left ⟨x.property,q.property,y.property,p.property⟩]

def EdgeBook.residual (W : EdgeBook e r I P) (z : 𝓞 K → PolyR) (x q y p : 𝓞 K) : PolyR :=
  defect e p q (z x) (z y) (W.extendD x q y p)

def EdgeBook.rowDefect (W : EdgeBook e r I P) (G : Arcs I P) (S : Finset (𝓞 K))
    (z : 𝓞 K → PolyR) (d : ℕ) (x : 𝓞 K) (f : 𝓞 K × 𝓞 K) : Powers J d → ℝ :=
  block d (W.residual z x f.1 (primeGo G S x f) f.2)

def EdgeBook.ErrorBound (W : EdgeBook e r I P) (G : Arcs I P) (z : 𝓞 K → PolyR)
    (d : ℕ) (E : ℝ) : Prop :=
  ∀ a ∈ G, ∀ j : Fin d, ‖blocks d (W.residual z a.1.1.val a.1.2.val a.2.1.val a.2.2.val) j‖ ≤ E

theorem EdgeBook.ErrorBound.rows (h : W.ErrorBound (inside G S) z d E)
    (j : Fin d) (x : 𝓞 K) (f : 𝓞 K × 𝓞 K) (hf : f ∈ primeRow G S x) :
    ‖W.rowDefect G S z (j.val+1) x f‖ ≤ E :=
  walkRow_transfer G (fun a => a.1.val) (fun a => a.2.val) S
    (fun x f y => ‖block (j.val+1) (W.residual z x f.1 y f.2)‖ ≤ E)
    (fun a b hab ha hb => h (a,b) (Finset.mem_filter.mpr ⟨hab,ha,hb⟩) j) x f hf

theorem adjusted_column (e : Coordinates K) (p q M : 𝓞 K) (x y : PolyR) (D X Y : Poly)
    (j : Fin d) (hl : PolyLevel e d M (adjustPoly e p q X Y D)) :
    ∃ z, applyReal (allPull e d j q) (blocks d x j + column (blocks d X j)) -
      applyReal (allPull e d j p) (blocks d y j + column (blocks d Y j)) =
        column (allPull e d j M *ᵥ z) + block (j.val+1) (defect e p q x y D) := by
  obtain ⟨v,hv⟩ := hl.blocks_level j
  refine ⟨v,?_⟩
  rw [← hv,← defect_adjust e p q x y D X Y,defect_block]
  have h (x : PolyR) (X : Poly) : block (j.val+1) (x+realPoly X) =
      blocks d x j + column (blocks d X j) := by
    rw [show block (j.val+1) (x+realPoly X) =
      block (j.val+1) x + block (j.val+1) (realPoly X) from rfl,realPoly_block]
    rfl
  rw [h,h]
  unfold allPull blocks
  abel

set_option maxHeartbeats 900000 in
theorem Success.equation (s : Success W A (inside G S) T k n)
    (hA : A.M = 1) (z : 𝓞 K → PolyR) (j : Fin A.d) :
    FinalEquation (allPull e A.d j) s.primes.prod
      (fun x => blocks A.d (z x) j + column (blocks A.d (s.τ x) j))
      (W.rowDefect G S z (j.val+1)) G S := by
  have hl (x q y p : 𝓞 K) (h : PolyLevel e A.d s.primes.prod
      (adjustPoly e p q (s.τ x) (s.τ y) (W.extendD x q y p))) :=
    adjusted_column e p q s.primes.prod (z x) (z y) (W.extendD x q y p)
      (s.τ x) (s.τ y) j h
  intro x f hf
  apply hl
  apply walkRow_transfer G (fun a => a.1.val) (fun a => a.2.val) S
    (fun x f y => PolyLevel e A.d s.primes.prod
      (adjustPoly e f.2 f.1 (s.τ x) (s.τ y) (W.extendD x f.1 y f.2))) _ x f hf
  rintro ⟨x,q⟩ ⟨y,p⟩ hab hx hy
  have h := (s.valid ((x,q),(y,p)) (Finset.mem_filter.mpr ⟨hab,hx,hy⟩)).compare.level
  change PolyLevel e A.d (A.M * s.primes.prod)
    (adjustPoly e p.val q.val (s.τ x.val) (s.τ y.val) (W.D ((x,q),(y,p)))) at h
  rw [hA,one_mul,← W.at_arc] at h
  exact h

end SarnakK.SimLift
