module

public import SarnakK.DetectKReturn

/-! # Uniform pigeonholing over dense sets of line samples -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

variable {Z Y I : Type} [Fintype Z] [Nonempty Z]
variable {M B : ℕ} {p p' : Z → Prop}

omit [Nonempty Z] in
theorem Dense.mono (h : Dense M p) (hp : ∀ z, p z → p' z) (hb : M ≤ B) :
    Dense B p' := by
  unfold Dense at *
  exact h.trans (Nat.mul_le_mul hb (Finset.card_le_card
    (Finset.monotone_filter_right _ fun z _ => hp z)))

theorem Dense.exists (h : Dense M p) : ∃ z, p z := by
  unfold Dense at h
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le h))
  exact ⟨z,(Finset.mem_filter.mp hz).2⟩

theorem Dense.pick (S : Finset I) (g : I → Z → Prop)
    (h : Dense M (fun z => ∃ i ∈ S, g i z)) :
    ∃ i ∈ S, Dense (M*S.card) (g i) := by
  let p := fun z => ∃ i ∈ S, g i z
  let _ : DecidablePred p := Classical.decPred p
  let A := Finset.univ.filter p
  have ha : Fintype.card Z ≤ M*A.card := h
  have ha' := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le ha)
  obtain ⟨z,hz⟩ := h.exists
  obtain ⟨j,hj,_⟩ := hz
  let _ : Nonempty I := ⟨j⟩
  have hs := Finset.card_pos.mpr (show S.Nonempty from ⟨j,hj⟩)
  choose! f hf hf' using (show ∀ z ∈ A, ∃ i ∈ S, g i z from fun _ hz => (Finset.mem_filter.mp hz).2)
  obtain ⟨i,hi,hi'⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf
    ((Nat.mul_div_le (A.card-1) S.card).trans_lt (by omega : A.card-1 < A.card))
  refine ⟨i,hi,?_⟩
  unfold Dense
  rw [Nat.mul_assoc]
  apply ha.trans
  apply Nat.mul_le_mul_left
  have h₁ : A.card ≤ S.card*(A.filter (fun z => f z = i)).card := by
    rw [Nat.mul_comm S.card]
    have := (Nat.div_lt_iff_lt_mul hs).mp hi'
    omega
  refine h₁.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro z hz
  obtain ⟨hz',rfl⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf' z hz'⟩

theorem Dense.from_mean {F : Z → ℝ} (hb : 0 < B) (hf : ∀ z, F z ≤ 1)
    (hg : 2/(B:ℝ) ≤ 𝔼 z, F z) : Dense B (fun z => (B:ℝ)⁻¹ ≤ F z) := by
  let p := fun z => (B:ℝ)⁻¹ ≤ F z
  let G (z : Z) : ℝ := if p z then 1 else 0
  have h (z : Z) : F z ≤ (B:ℝ)⁻¹ + G z := by
    unfold G
    split
    · exact (hf z).trans (le_add_of_nonneg_left (by positivity))
    · rename_i hn
      rw [add_zero]
      exact le_of_not_ge hn
  have h₁ := hg.trans (Finset.expect_le_expect fun z _ => h z)
  rw [Finset.expect_add_distrib,Fintype.expect_const] at h₁
  have h₂ : (B:ℝ)⁻¹ ≤ 𝔼 z, G z := by rw [div_eq_mul_inv] at h₁; linarith
  simp only [Fintype.expect_eq_sum_div_card,G,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    mul_one] at h₂
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at h₂
  unfold Dense
  exact_mod_cast h₂

end SarnakK.PrimeTransfer.MarkWave.Weyl
