module

public import SarnakK.MarkWaveTests

/-!
# Eliminating zero dimensional fibres

This includes both the constant branch and every presentation with
an empty coordinate list. No equidistribution of the base orbit is
required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {k N r s u v i : ℕ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)]
    {G : Fibre K} {w : Track ↥(cube e N)} {T U : Finset Letter} {τ ρ a : ℝ}

theorem BaseCase.singleton (h : BaseCase e i v P N)
    (hw : Controlled w.read r u) (hg : Controlled G.read s u)
    (hk : k ≤ v) (hu : u+u ≤ v) (hr : r+s ≤ v) (hp : 0 < v)
    [Subsingleton G.X] (hG : G.paths.Nonempty) :
    (G.problem k P w).comparison (ratio K i) (v:ℝ)⁻¹ := by
  obtain ⟨t,ht,hf⟩ := Fibre.tests_allowed (P := P) hw hg hk hu hp
  obtain ⟨x,hx⟩ := hG
  refine h hr ht (x := fun v => (w.atSite v,x v.val)) ⟨x,hx,fun v => rfl⟩ ?_ hf
  rintro d r y ⟨z,_,hz⟩ v
  exact (hz v).trans (Prod.ext rfl (Subsingleton.elim _ _))

omit [∀ d, Fintype (PrimeAlphabet P d)] in
theorem Fibre.family_rank_zero (b : Option ↥T) (h : (family e T b).rank = 0) :
    Subsingleton (family e T b).X ∧ (family e T b).paths.Nonempty := by
  cases b with
  | none => exact ⟨inferInstanceAs (Subsingleton Unit),fun _ => (),Set.mem_univ _⟩
  | some b =>
    change b.val.data.dim = 0 at h
    let _ : IsEmpty (Fin b.val.data.dim) := by rw [h]; infer_instance
    refine ⟨⟨fun x y => funext (fun j => isEmptyElim j)⟩,fun _ => (0 : Space b.val.data.dim),?_⟩
    exact fun j => isEmptyElim j

def PositiveComparison (e : Coordinates K) (T U : Finset Letter) (k : ℕ)
    (P : Finset (𝓞 K)) [∀ d, Fintype (PrimeAlphabet P d)] (N : ℕ) (τ ρ t : ℝ) : Prop :=
  ∀ z : Fin (steps τ) → Witness e U, ∀ b ∈ T, 0 < b.data.dim →
    ((Fibre.letter e b).problem k P (Witness.track z (steps_pos τ) N)).comparison ρ t

theorem PositiveComparison.product (h : PositiveComparison e T U k P N τ (ratio K i) (v:ℝ)⁻¹)
    (hb : BaseCase e i v P N) (hT : ∀ b ∈ T, SmallLetter b u)
    (hU : ∀ b ∈ U, SmallLetter b u) (hk : k ≤ v) (hu : u+u ≤ v)
    (hr : steps τ*u + u ≤ v) (hp : 0 < v) (ht : (v:ℝ)⁻¹ ≤ allowance T τ a) :
    ProductComparison e T U k P N τ (ratio K i) a := by
  intro z b
  apply LiftComparison.weaken _ ht
  rcases Nat.eq_zero_or_pos (Fibre.family e T b).rank with h₀|h₁
  · obtain ⟨hX,hG⟩ := Fibre.family_rank_zero b h₀
    exact hb.singleton (Witness.track_control hU z _ N) (Fibre.family_control hT b) hk hu hr hp hG
  cases b with
  | none => exact False.elim (Nat.lt_irrefl 0 h₁)
  | some b => exact h z b.val b.property h₁

end SarnakK.PrimeTransfer.MarkWave
