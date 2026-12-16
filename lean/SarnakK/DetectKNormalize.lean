module

public import SarnakK.DetectKRelation

/-! # A normalized bracket obstruction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B H L M P T : ℕ} {k : I → ℤ}
    {A : Finset ℕ} {ζ γ : I → ℝ} {x : ℕ → I → ℝ} {α β ε : ℝ}


theorem normalize (hm : 11 ≤ M) (hr : Fintype.card I ≤ r)
    (hi : Fintype.card I ≤ M) (hl : 8*M ≤ L)
    (ha : A ⊆ Finset.range L) (hd : L ≤ M*A.card)
    (hx : Lift M γ x) (hz : ∀ i, |ζ i| ≤ 1) (hj : ∃ i, |ζ i| = 1)
    (hu : (L:ℝ)*|α| ≤ M)
    (hit : ∀ h ∈ A, |β + h*α + dot ζ (x h)| ≤ 1/(M:ℝ)^normalizeCost r) :
    Relation L (M^normalizeCost r) γ := by
  have hp : 0 < M := by omega
  have ht : 2 ≤ M^8 := (by omega : 2 ≤ M).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨q,_,hq,k,hk,hk',hk''⟩ := approximate_row ht hr hz hj
  let ε := 2/(M:ℝ)^6
  have h₁ : (1:ℝ) ≤ M := by exact_mod_cast hp
  have h₂ : (2048:ℝ) ≤ (M:ℝ)^4 :=
    (by norm_num : (2048:ℝ) ≤ 11^4).trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) 4)
  have h₃ : 512*(M:ℝ)^2*(ε+ε) ≤ 1 := by
    unfold ε
    rw [← add_div,← mul_div_assoc,div_le_one (by positivity),show 6 = 4+2 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity) |>.trans' (by linarith)
  have h₄ : (q:ℝ)*(1/(M:ℝ)^normalizeCost r)+(M:ℝ)*M*(1/↑(M^8:ℕ)) ≤ ε := by
    rw [normalizeCost,pow_add,pow_mul (M:ℝ) 8 r,Nat.cast_pow]
    calc
      _ ≤ ((M:ℝ)^8)^r * (1/(M^8*((M:ℝ)^8)^r)) + (M:ℝ)*M*(1/(M:ℝ)^8) := by
        gcongr
        exact_mod_cast hq
      _ = 1/(M:ℝ)^8+1/(M:ℝ)^6 := by field_simp
      _ ≤ 1/(M:ℝ)^6+1/(M:ℝ)^6 := by gcongr; norm_num
      _ = _ := by unfold ε; ring
  have h₅ (h) (hh : h ∈ A) : Near (q*β+h*(form k γ + q*α)) ε :=
    (hx.approx hi hk'' (by positivity) (hit h hh)).mono h₄
  obtain ⟨a,hp',ha',b,hb⟩ := linear_recurrence hp hl ha hd (by unfold ε; positivity) h₃ h₅
  have h₆ : ε+ε ≤ 1 := by
    have h : (1:ℝ) ≤ 512*M^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h₁)
    exact (le_mul_of_one_le_left (by unfold ε; positivity) h).trans h₃
  exact absorb hm (by omega) hp' ha' hq hk hk' hu
    (hb.trans (mul_le_of_le_one_right (by positivity) h₆))

end SarnakK.PrimeTransfer.MarkWave.OneParameter
