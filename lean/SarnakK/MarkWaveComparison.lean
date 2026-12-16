module

public import SarnakK.MarkWaveScoreLift

/-!
# Simultaneous comparison gives the required single-wave lifting test

There is one product problem per observable of the fixed dictionary,
and one additional problem for the constant wave. The test family
already contains every phase and every choice of cuts.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {k N : ℕ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {T : Finset Letter}
    {W : Set (↥(cube e N) → ℂ)} {τ ρ a : ℝ}

def allowance (T : Finset Letter) (τ a : ℝ) :=
  τ / (8*a*((T.card:ℝ)+1))

def Compares (e : Coordinates K) (T : Finset Letter) (k : ℕ)
    (P : Finset (𝓞 K)) [∀ d, Fintype (PrimeAlphabet P d)]
    (N : ℕ) (W : Set (↥(cube e N) → ℂ)) (τ ρ a : ℝ) : Prop :=
  ∀ z : Fin (steps τ) → ↥(cube e N) → ℂ, (∀ i, z i ∈ W ∧ unit (z i)) →
    ∃ w : Track ↥(cube e N),
      (∀ v, w.read (w.atSite v) = ((steps τ:ℝ)⁻¹ • (∑ i, z i)) v) ∧
      ∀ i : Option ↥T, ((Fibre.family e T i).problem k P w).comparison ρ (allowance T τ a)

theorem allowance_pos (T : Finset Letter) (ht : 0 < τ) (ha : 1 ≤ a) :
    0 < allowance T τ a := by
  have ha' := zero_lt_one.trans_le ha
  unfold allowance
  positivity

theorem Compares.lift_rows (h : Compares e T k P N W τ ρ a)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (ht : 0 < τ) (hρ : 0 ≤ ρ) (ha : 1 ≤ a) :
    LiftRows (cubeClasses e P N) (cutRows e (latticeWaves e T) k P N)
      (cutWords e (latticeWaves e T) k N) W τ ρ a := by
  intro z hz
  obtain ⟨w,hw,hc⟩ := h z hz
  have ha' := zero_lt_one.trans_le ha
  have hb := allowance_pos T ht ha
  have he : a * (Fintype.card (Option ↥T) * allowance T τ a) = τ/8 := by
    rw [Fintype.card_option,Fintype.card_coe,Nat.cast_add,Nat.cast_one,allowance]
    field_simp
  have he' : allowance T τ a ≤ τ/8 := by
    rw [← he]
    have : 1 ≤ (Fintype.card (Option ↥T):ℝ) := by exact_mod_cast
      (show 1 ≤ Fintype.card (Option ↥T) from Fintype.card_pos)
    exact (le_mul_of_one_le_left hb.le this).trans
      (le_mul_of_one_le_left (by positivity) ha)
  obtain ⟨E,hE,hg⟩ := LiftProblem.simultaneous
    (family := fun i => (Fibre.family e T i).problem k P w) hρ hc
  refine ⟨E,(mul_le_mul_of_nonneg_left hE ha'.le).trans_eq he,?_⟩
  intro d r hr f hf
  obtain ⟨b,hm,hs⟩ := alphabet_lift hp (steps_pos τ) hb.le hw (hg d r hr) hf
  exact ⟨b,hm,hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)) (size_nonneg ..)))⟩

theorem rows_of_comparison (h : Compares e T k P N W τ ρ a)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (ht : 0 < τ) (hρ : 0 ≤ ρ) (ha : 1 ≤ a)
    {t : ℝ} (hw : DetectRows (cubeClasses e P N)
      (cutRows e (latticeWaves e T) k P N) W t τ ρ a) :
    RowTests e (latticeWaves e T) k P N t ρ a :=
  ⟨τ,ht,W,hw,h.lift_rows hp ht hρ ha⟩

end SarnakK.PrimeTransfer.MarkWave
