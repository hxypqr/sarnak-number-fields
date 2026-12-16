module

public import SarnakK.DetectKCauchy

/-! # Counting pairs by their separation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators


variable {H : ℕ} {A : Finset ℕ}

def diff (h k : Fin H) := (h.val-k.val)+(k.val-h.val)

theorem diff_lt (h k : Fin H) : diff h k < H := by
  unfold diff
  omega

theorem count (h : Fin H) :
    (Finset.univ.filter fun k => diff h k ∈ A).card ≤ 2*A.card := by
  let F := fun k : Fin H => (decide (h ≤ k),diff h k)
  rw [show 2*A.card = ((Finset.univ : Finset Bool) ×ˢ A).card by simp]
  apply Finset.card_le_card_of_injOn F
  · intro k hk
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩
  intro k _ l _ hkl
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hkl
  simp only [decide_eq_decide] at h₁
  unfold diff at h₂
  omega

theorem pair_bound (hH : 0 < H) {ε : ℝ} (he : 0 ≤ ε) (F : Fin H → Fin H → ℝ)
    (hf : ∀ h k, F h k ≤ 1)
    (hit : ∀ h k, ε < F h k → diff h k ∈ A) :
    (𝔼 h, 𝔼 k, F h k) ≤ ε + 2*A.card/H := by
  let _ : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  rw [← Fintype.expect_const (ι := Fin H) (ε + _)]
  apply Finset.expect_le_expect
  intro h _
  let g (k : Fin H) : ℝ := if diff h k ∈ A then 1 else 0
  have hg (k : Fin H) : F h k ≤ ε + g k := by
    unfold g
    split
    · exact (hf h k).trans (le_add_of_nonneg_left he)
    · rename_i hn
      rw [add_zero]
      exact le_of_not_gt fun h' => hn (hit h k h')
  refine (Finset.expect_le_expect fun k _ => hg k).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  apply add_le_add_right
  simp only [Fintype.expect_eq_sum_div_card,g,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    mul_one,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (by exact_mod_cast count (A := A) h) (by positivity)

end SarnakK.PrimeTransfer.MarkWave.Weyl
