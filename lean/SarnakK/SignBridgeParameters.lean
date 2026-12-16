module

public import SarnakK.RaisingBridgeParameters

/-!
# Table entropy with separate prime and word scales

The list length is chosen with a second index j bounding the
logarithm of the word side. The prime size is still 2^i. Keeping
these indices distinct in the table and sampling estimates allows
the sign argument to use j of order i squared.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw Real
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem extended_table_cost (e : Coordinates K) (M : ℝ) (k l : ℕ)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ F : ℝ, 0 < F ∧ ∀ {i j h : ℕ} {P : Finset (𝓞 K)} {T : Type}
      [Fintype T] [Nonempty T],
    i ≤ j → 0 < h → log h ≤ B*((j:ℝ)+1) → Fintype.card T ≤ h^k →
    P.Nonempty → (∀ p ∈ P, Prime (Ideal.span {p})) → P ⊆ annulus K 2 (2^i : ℕ) →
    (∑ d : ↥P, primeWeight P d.val * tableCost e h M (Fin (l*(j+1)) → T) d) ≤
      F*((j:ℝ)+1)^2 := by
  let A := ((tiles e (M+1)).card : ℝ)
  let F := (dK:ℝ) + (dK*B + A*(1 + (l:ℝ)*k*B))
  have hd : 0 < dK := Module.finrank_pos
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨F,by unfold F; positivity,?_⟩
  intro i j h P T _ _ hij hh hlog hT hne hp hsub
  have hx : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx' := le_self_pow₀ hx (by decide : 2 ≠ 0)
  have hl : log ((cube e h).card) ≤ (dK:ℝ)*B*((j:ℝ)+1)^2 := by
    rw [card_cube,Nat.cast_pow,log_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hlog.trans (mul_le_mul_of_nonneg_left hx' hB)) (Nat.cast_nonneg _)
  have hu := mul_le_mul_of_nonneg_left (log_list_option (l := l) hT hlog) hA
  have hcost (d : ↥P) : tableCost e h M (Fin (l*(j+1)) → T) d ≤ F*((j:ℝ)+1)^2 := by
    have hj : (i:ℝ)+1 ≤ ((j:ℝ)+1)^2 :=
      (add_le_add (Nat.cast_le.mpr hij) le_rfl).trans hx'
    have hm := (log_prime_bound (hp d.val d.property) (hsub d.property)).trans
      (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _))
    unfold tableCost F
    rw [add_mul,add_mul,mul_assoc A]
    exact add_le_add hm (add_le_add hl hu)
  calc
    _ ≤ ∑ d : ↥P, primeWeight P d.val * (F*((j:ℝ)+1)^2) := Finset.sum_le_sum
      fun d _ => mul_le_mul_of_nonneg_left (hcost d) (primeWeight_nonneg _ _)
    _ = _ := by
      rw [← Finset.sum_mul,Finset.sum_coe_sort P (primeWeight P),primeWeight_sum hne hp,one_mul]

set_option maxHeartbeats 1400000 in
theorem extended_table_parameters (e : Coordinates K) (k : ℕ) (M R : ℝ)
    {B c Z J S E H ε η : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hZ : 0 < Z) (hJ : 0 ≤ J)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ i : ℕ in atTop, ∀ j ≥ i, ((j:ℝ)+1)^7 ≤ ((2^i : ℕ):ℝ) →
      ∀ {h : ℕ} {P : Finset (𝓞 K)} {T : Type} [Fintype T] [Nonempty T]
      {s Y : ℝ}, 0 < h → ((j:ℝ)+1)^7 ≤ h → log h ≤ B*((j:ℝ)+1) →
      Fintype.card T ≤ h^k → P.Nonempty → (∀ p ∈ P, Prime (Ideal.span {p})) →
      P ⊆ annulus K 2 (2^i : ℕ) →
      2/(P.card : ℝ) ≤ J*((i:ℝ)+1)/((2^i : ℕ) : ℝ)^dK →
      ((2^i : ℕ) : ℝ)^(2*dK+1) ≤ Y → 0 ≤ s → s ≤ S →
      ∃ (m : ℕ) (θ B₀ : ℝ), 0 < m ∧ 0 < θ ∧
        32 * log (4 * (cube e h).card) ≤ (m : ℝ) * η^2 ∧ H ≤ B₀ ∧
        (∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B₀) ∧
        samplingBudget s (E/Y) B₀ H R
          ((4*((2^i : ℕ) : ℝ)/h)^dK+c) (2^dK+c) Z (2/(P.card : ℝ)) θ
          (∑ d : ↥P, primeWeight P d.val * tableCost e h M (Fin m → T) d) P.card ε := by
  obtain ⟨l,hl,hlen⟩ := list_length e hB hη
  obtain ⟨F,hF,hcost⟩ := extended_table_cost e M k l hB
  have hd : 0 < dK := Module.finrank_pos
  have hsamp := sampling_balance (C := 2^dK+c) (S := S) (T := 4^dK+c)
    (K := E*S*(2^dK*H)^2) (by positivity) hZ hJ (by positivity) hF.le he H R
  obtain ⟨r,hr⟩ := eventually_atTop.mp hsamp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with i hi j hij hn
  have hj : (i:ℝ)+1 ≤ (j:ℝ)+1 := add_le_add (Nat.cast_le.mpr hij) le_rfl

  intro h P T _ _ s Y hh hh' hlog hT hne hp hsub hcard hY hs hs'
  let x := (j:ℝ)+1
  let n := ((2^i : ℕ) : ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hn' : 1 ≤ n := (one_le_pow₀ hx).trans hn
  have hn₀ : 0 < n := zero_lt_one.trans_le hn'
  have hN : x^7 ≤ n^dK := hn.trans (le_self_pow₀ hn' hd.ne')
  have hx' := zero_lt_one.trans_le hx
  refine ⟨l*(j+1),x^4/n^dK,(2*n)^dK*H,by positivity,by positivity,hlen j h hh hlog,?_,?_,?_⟩
  · exact le_mul_of_one_le_left hH (one_le_pow₀ (by linarith only [hn'] : 1 ≤ 2*n))
  · intro d
    exact mul_le_mul_of_nonneg_right (annular_mass (by norm_num) hn₀ (hsub d.property)).2 hH
  exact hr ((j:ℝ)+1) (by linarith only [hi,hj]) hN (by positivity) (overlap_at_scale hd hx hn hh' hc)
    (hcost hij hh hlog hT hne hp hsub) (by positivity) (hcard.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj hJ) (by positivity))) hs hs'
    (variation_at_scale hx hn hY hE hs hs')

end SarnakK.WeightedDescent.Harmonic
