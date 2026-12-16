module

public import SarnakK.LawEntropyLogRange

/-!
# Uniform logarithmic costs of an individual slot
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Hecke Seed CellLaw EntropyScale Filter Topology
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ}

theorem bins_one (K : Type) [Field K] [NumberField K] (C L : ℕ) : 1 ≤ bins K C L := by
  unfold bins
  exact_mod_cast (show 1 ≤ Fintype.card (Colours (dim K) C L) from Fintype.card_pos)

theorem Range.cost_one (Y : Range P G) : 1 ≤ Y.cost := by
  have hv := Y.pos
  have hc := P.pos
  have hb := bins_pos K C L
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
    (le_add_of_nonneg_right (by positivity))

theorem Range.cost_log (Y : Range P G) (hv : 1 ≤ Y.v) :
    Real.log Y.cost ≤ 2 + Real.log (1 + 8/P.c) + Real.log (bins K C L) +
      Real.log (Y.stop:ℝ) := by
  have hv' := Y.pos
  have hp := P.pos
  have hb := bins_pos K C L
  have ht : 1 ≤ Y.stop := Nat.mul_pos (by positivity) ((by decide : 0 < 5).trans_le Y.five)
  have ht' : 1 ≤ (Y.stop : ℝ) := by exact_mod_cast ht
  have h := one_le_mul_of_one_le_of_one_le (bins_one K C L) ht'
  have he : 1 + 8 * bins K C L * Y.stop / P.c ≤
      (1+8/P.c) * bins K C L * Y.stop := by
    simp only [div_eq_mul_inv]
    linarith only [h]
  rw [cost,Real.log_mul (by positivity) (by positivity),Real.log_exp]
  have hm := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity)] at hm
  have hinv : Y.v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  linarith only [hm,hinv]

namespace Chain
variable (B : Chain P G u)

theorem log_price (j : ℕ) : Real.log (B.price j) =
    ∑ s, Real.log (B.level j s).cost :=
  Real.log_prod (fun s _ => (zero_lt_one.trans_le (B.level j s).cost_one).ne')

theorem price_one (j : ℕ) : 1 ≤ B.price j :=
  Finset.one_le_prod₀ fun s _ => (B.level j s).cost_one

theorem log_slot (i : ℕ) : Real.log (B.slot i).cost ≤
    2 + Real.log (1 + 8/P.c) + Real.log (bins K C L) + Real.log (B.start (i+1)) := by
  have hs : 0 < (B.slot i).stop :=
    Nat.mul_pos (by positivity) ((by decide : 0 < 5).trans_le (B.slot i).five)
  refine ((B.slot i).cost_log (B.quota_one i)).trans (add_le_add le_rfl
    (Real.log_le_log (Nat.cast_pos.mpr hs) (Nat.cast_le.mpr ?_)))
  rw [B.start_next]
  exact Nat.le_mul_of_pos_left _ (by decide)

structure Cheap (B : Chain P G u) : Prop where
  early : ∀ i < prefixSize u, Real.log (B.slot i).cost ≤ 8*u
  all : ∀ i < slotCount u, Real.log (B.slot i).cost ≤ 3*u^15
  front : ∀ i ≤ prefixSize u, Real.log (B.start i) ≤ 6*u
  full : ∀ i ≤ slotCount u, Real.log (B.start i) ≤ u^15

end Chain

theorem cheap (P : Source A) (C : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Mesh K C (meshSize (Module.finrank ℚ K) c n)},
      ∀ B : Chain P G n, B.first = initial n → B.Cheap := by
  filter_upwards [ranges_small P,bins_log K C hc,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 + Real.log (1 + 8/P.c)))] with n hr hb hn
  intro G B hB
  obtain ⟨h₁,h₂⟩ := hr B hB
  refine ⟨fun i hi => (B.log_slot i).trans ?_,fun i hi => (B.log_slot i).trans ?_,h₁,h₂⟩
  · linarith only [h₁ (i+1) hi,hb,hn]
  · have h : (n:ℝ) ≤ (n:ℝ)^15 := le_self_pow₀ B.one (by decide)
    linarith only [h₂ (i+1) hi,hb,hn,h]

end SarnakK.OrdinaryLaw.EntropyGrid
