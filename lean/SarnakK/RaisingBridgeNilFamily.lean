module

public import SarnakK.RaisingBridgeArchWitness
public import SarnakK.MarkWaveExact

/-!
# Bounded polynomial orbits on separated windows

A presentation and its observable can change with the index of the
window. The trajectory has bounded degree and unrestricted real
coefficients. The group laws carry rational coefficient bounds.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

structure PolySize {ι : Type} (s D : ℕ) (p : MvPolynomial ι ℚ) : Prop where
  degree : p.totalDegree ≤ s
  num : ∀ m, (p.coeff m).num.natAbs ≤ D
  den : ∀ m, (p.coeff m).den ≤ D

structure NilSize {p : Presentation} (M : Realization p) (s D : ℕ) : Prop where
  exactAction : M.Exact
  sorted : Monotone M.law.weight
  gen : ∀ i, M.law.coord (M.gen i) = Pi.single i 1
  integral : ∀ x, x ∈ M.lattice ↔ ∀ i, ∃ z : ℤ, M.law.coord x i = z
  weight : ∀ i, M.law.weight i ≤ s
  mul : ∀ i, PolySize s D (M.law.mulPoly i)
  inv : ∀ i, PolySize s D (M.law.invPoly i)
  lip : p.L ≤ D
  modulus : ∀ x y : Space p.dim, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    p.L * ‖p.chart.displacement x y‖ ≤ D * ‖x-y‖

def NilAtom (e : Coordinates K) (r s D : ℕ) (f : 𝓞 K → ℂ) : Prop :=
  (∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ n, f n = z) ∨
  ∃ (b : Letter) (M : Realization b.data), b.data.dim ≤ r ∧ NilSize M s D ∧
    ∃ x : 𝓞 K → Space b.data.dim, LatticeTrajectory e s x ∧ f = b.F ∘ x

def NilFamily (e : Coordinates K) (f : 𝓞 K → ℂ) (L X H B c : ℝ) (r s D : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D ∧ CutWindows e x I L X H B c k ∧
    ∃ ψ g : ι → 𝓞 K → ℂ, WindowPeriod ψ D ∧ (∀ j, NilAtom e r s D (g j)) ∧
      X^dK/(D:ℝ) ≤ windowTotal I L X f ψ g

variable {e : Coordinates K} {r s D r' s' D' : ℕ} {f : 𝓞 K → ℂ}

theorem PolySize.mono {ι : Type} {p : MvPolynomial ι ℚ} (h : PolySize s D p)
    (hs : s ≤ s') (hD : D ≤ D') : PolySize s' D' p :=
  ⟨h.degree.trans hs,fun m => (h.num m).trans hD,fun m => (h.den m).trans hD⟩

theorem NilSize.identity {p : Presentation} {M : Realization p} (h : NilSize M s D) :
    M.law.coord 1 = 0 := h.exactAction.zero

theorem NilSize.displacement {p : Presentation} {M : Realization p} (h : NilSize M s D) :
    ∀ x y, p.chart.displacement (M.law.coord x) (M.law.coord y) =
      M.law.coord (x*y⁻¹) := h.exactAction.diff

theorem NilSize.mono {p : Presentation} {M : Realization p} (h : NilSize M s D)
    (hs : s ≤ s') (hD : D ≤ D') : NilSize M s' D' :=
  ⟨h.exactAction,h.sorted,h.gen,h.integral,fun i => (h.weight i).trans hs,
    fun i => (h.mul i).mono hs hD,fun i => (h.inv i).mono hs hD,
    h.lip.trans (Nat.cast_le.mpr hD),fun x y hx hy => (h.modulus x y hx hy).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) (norm_nonneg _))⟩

theorem NilAtom.mono (hf : NilAtom e r s D f) (hr : r ≤ r') (hs : s ≤ s') (hD : D ≤ D') :
    NilAtom e r' s' D' f := by
  rcases hf with h|⟨b,M,hb,hm,x,hx,h⟩
  · exact Or.inl h
  exact Or.inr ⟨b,M,hb.trans hr,hm.mono hs hD,x,fun i => (hx i).raise hs,h⟩

theorem NilAtom.unit (hf : NilAtom e r s D f) (n : 𝓞 K) : ‖f n‖ ≤ 1 := by
  rcases hf with ⟨z,hz,h⟩|⟨b,M,hb,hm,x,hx,rfl⟩
  · exact (congrArg norm (h n)).trans_le hz
  exact b.obs.unit (x n)

theorem NilAtom.zero_dim (hf : NilAtom e 0 s D f) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ n, f n = z := by
  rcases hf with h|⟨b,M,hb,hm,x,hx,rfl⟩
  · exact h
  refine ⟨b.F (x 0),b.obs.unit _,fun n => congrArg b.F ?_⟩
  funext i
  exact False.elim (Nat.not_lt_zero i.val (i.isLt.trans_le hb))

end SarnakK.PrimeTransfer
