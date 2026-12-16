module

public import SarnakK.SignBridgeErase
public import SarnakK.SignBridgePolynomial
public import SarnakK.BallCodes

/-!
# Removing the top prime weight from adaptive cube tests

First fix the cube and the prime band. The averaging limit in the
sampling radius sees the public residue jointly with all top residues.
Then the dictionary and the row cap may grow with the prime scale.
The estimate is uniform in the selected word on every cube.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Filter Topology NumberField OrdinaryLaw
open scoped Classical BigOperators NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def removalScale (d P H : ℕ) (G : ℝ) :=
  (5/4*(P : ℝ)^d / (H : ℝ)^d + 1)*G

theorem BallSupply.removal_rate (Q : BallSupply K)
    {P J : ℕ → ℕ} {B η : ℕ → ℝ} {k : ℕ} (hP : Tendsto P atTop atTop)
    (hb : ∀ᶠ n in atTop, 1 ≤ B n ∧ (B n)^5 ≤ (P n : ℝ))
    (hj : ∀ᶠ n in atTop, 0 < J n ∧ (J n : ℝ) ≤ (P n : ℝ)^k)
    (hm : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n * (P n : ℝ) ≤ 1) :
    RemovalRate (fun n => (Q.T (P n)).card) J B η := by
  obtain ⟨c,hc,hcount⟩ := Q.lower
  have hx : Tendsto (fun n => (P n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hP
  refine RemovalRate.of_polynomial hc hx ?_ hb hj hm
  filter_upwards [hP.eventually hcount,hx.eventually (eventually_gt_atTop 1)] with n hn h
  have hp : (P n : ℝ) ≤ (P n : ℝ)^dK := by
    simpa only [pow_one] using pow_le_pow_right₀ h.le (show 1 ≤ dK from Module.finrank_pos)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le)
    (Real.log_pos h).le).trans hn

theorem BallSupply.erase_public (Q : BallSupply K) (e : Coordinates K)
    {P H : ℕ → ℕ} (hP : Tendsto P atTop atTop) (hH : Tendsto H atTop atTop)
    {A : ℕ → ℝ → Finset (𝓞 K)} {W : ℕ → ℝ → ℝ}
    (reg : ∀ n, RegularWindows (A n) (W n))
    (q : ℕ → Ideal (𝓞 K)) [∀ n, Fintype (𝓞 K ⧸ q n)]
    (hq : ∀ᶠ n in atTop, ∀ p ∈ Q.T (P n), IsCoprime (q n) (Ideal.span {p}))
    {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    (ρ : ∀ n, 𝓞 K ⧸ q n → ℝ)
    (hρ : ∀ n b, 0 ≤ ρ n b) (hmean : ∀ n, (𝔼 b, ρ n b) = 1)
    (g : ∀ n, 𝓞 K ⧸ q n → ↥(cube e (H n)) → ℂ)
    (D : ∀ n, 𝓞 K ⧸ q n → J n → ↥(cube e (H n)) → ℂ)
    {G η : ℕ → ℝ} (hg : ∀ᶠ n in atTop, ∀ b x, ‖g n b x‖ ≤ G n)
    (hd : ∀ᶠ n in atTop, ∀ b j x, ‖D n b j x‖ ≤ 1)
    (hG : ∀ᶠ n in atTop, 0 < G n) (hη : ∀ᶠ n in atTop, 0 ≤ η n)
    (hr : RemovalRate (fun n => (Q.T (P n)).card) (fun n => Fintype.card (J n))
      (fun n => removalScale dK (P n) (H n) (G n)) η) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ᶠ X in atTop,
      ∀ φ : 𝓞 K → ↥(cube e (H n)) → ℂ,
      (∀ m ∈ A n X, 0 < ρ n (Ideal.Quotient.mk (q n) m) → ∃ j, ∀ x, ‖φ m x - D n (Ideal.Quotient.mk (q n) m) j x‖ ≤ η n) →
      (∑ m ∈ A n X, ρ n (Ideal.Quotient.mk (q n) m) * ‖𝔼 x : ↥(cube e (H n)),
        ((markAt (Q.T (P n)) (m+x.val) - 1 : ℝ) : ℂ) *
          (g n (Ideal.Quotient.mk (q n) m) x * φ m x)‖) ≤
        δ * ((A n X).card + W n X) := by
  intro δ hδ
  obtain ⟨c,hc,hrows⟩ := ideal_rows e
  have hthr := hr.threshold (div_pos hδ (by positivity : 0 < c+1))
  have hne := hP.eventually (eventually_atTop.mpr Q.nonempty_tail)
  have hx : Tendsto (fun n => (H n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hH
  filter_upwards [hthr,hne,hP.eventually (eventually_gt_atTop 0),
    hH.eventually (eventually_gt_atTop 0),hx.eventually hrows,hq,hg,hd,hG,hη]
    with n ht hn hp hh hrow hq' hg' hd' hG' hη'
  obtain ⟨ε,he,he',hsize,hlarge,hsmall⟩ := ht
  let L := 5/4*(P n : ℝ)^dK / (H n : ℝ)^dK
  have hL : 0 < L := by unfold L; positivity
  have hcap (p : 𝓞 K) (ht : p ∈ Q.T (P n)) :
      (Ideal.absNorm (Ideal.span {p}) : ℝ) ≤ L * (H n : ℝ)^dK := by
    unfold L
    rw [div_mul_cancel₀ _ (by positivity)]
    exact (Q.bounds _ _ ht).2.2
  let _ : ∀ i : ↥(Q.T (P n)), Fintype (𝓞 K ⧸ Ideal.span ({i.val} : Set (𝓞 K))) :=
    Q.single (P n)
  have hprime := fun p ht => (Q.bounds (P n) p ht).1
  have hcop := principal_primes_coprime _ hprime (Q.inj (P n))
  have h := delete_marked_tests (reg n) e hh (Q.T (P n)) (q n) hq' hcop
    (fun p ht => (hprime p ht).ne_zero) hL hc hcap
    (fun p ht => hrow (fun x : ↥(cube e (H n)) => -x.val) (neg_cube_injective e (H n))
      (neg_cube_diameter e) (Ideal.span {p}) (hprime p ht).ne_zero)
    (ρ n) (hρ n) (hmean n) (g n) (D n) hg' hd' hG' hη' he he' hδ hsize hlarge
  have hb : (L+c+1)*G n*(4*ε+η n) ≤ δ := by
    change ((L+1)*G n)*(4*ε+η n) ≤ δ/(c+1) at hsmall
    have h₁ := (le_div_iff₀ (by positivity : 0 < c+1)).mp hsmall
    have h₂ : L+c+1 ≤ (L+1)*(c+1) := by nlinarith only [mul_pos hL hc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hG'.le)
      (by positivity : 0 ≤ 4*ε+η n)).trans ((by ring : (L+1)*(c+1)*G n*(4*ε+η n) =
        (L+1)*G n*(4*ε+η n)*(c+1)).trans_le h₁)
  filter_upwards [h] with X hX φ hφ
  rw [mul_add δ,mul_comm δ ((A n X).card : ℝ)]
  exact (hX φ hφ).trans (add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) le_rfl)

end SarnakK.Hecke
