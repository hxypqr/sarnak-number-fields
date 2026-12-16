module

public import SarnakK.KaiKEulerPairs

/-!
# The local estimate for a general pairwise-surjective family

The error after removing the single-event contribution is controlled
by the second factorial moment of the number of failed unit tests.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {d t p : ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "Maps" => Fin t → (Fin d → ℤ) →ₗ[ℤ] 𝓞 K


private theorem loss_bound {I : Type} (s : Finset I) (a : I → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) :
    1 - ∏ i ∈ s, (1 - a i) ∈ Set.Icc (0:ℝ) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hp : 0 ≤ ∏ j ∈ s, (1 - a j) :=
      Finset.prod_nonneg fun j _ => sub_nonneg.mpr (ha j).2
    constructor
    · nlinarith [ih.1,(ha i).1]
    · nlinarith [ih.1,ih.2,(ha i).1]

/-- Pairwise independence gives a second-order bound even when the
joint distribution is not the product distribution. -/
theorem pairwise_error {I Z : Type} [Fintype Z] [Nonempty Z] (s : Finset I)
    (a : I → Z → ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i z, a i z ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i, (𝔼 z, a i z) = u)
    (hc : ∀ i j, i ≠ j → (𝔼 z, a i z * a j z) = u^2) :
    |(𝔼 z, ∏ j ∈ s, (1 - a j z)) - (1-u)^s.card| ≤
      (s.card:ℝ)^2 * u^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let P (z : Z) := ∏ j ∈ s, (1 - a j z)
    have hp (z : Z) := loss_bound s (fun j => a j z) (fun j => ha j z)
    have h₀ : 0 ≤ 𝔼 z, a i z * (1 - P z) :=
      Finset.expect_nonneg fun z _ => mul_nonneg (ha i z).1 (hp z).1
    have h₁ : (𝔼 z, a i z * (1 - P z)) ≤ (s.card:ℝ)*u^2 := by
      calc
        _ ≤ 𝔼 z, a i z * ∑ j ∈ s, a j z :=
          Finset.expect_le_expect fun z _ => mul_le_mul_of_nonneg_left (hp z).2 (ha i z).1
        _ = ∑ _j ∈ s, u^2 := by
          simp only [Finset.mul_sum]
          rw [Finset.expect_sum_comm]
          exact Finset.sum_congr rfl fun j hj => hc i j (fun he => hi (he.symm ▸ hj))
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
    have hh := loss_bound s (fun _ => u) (fun _ => hu)
    rw [Finset.prod_const, Finset.sum_const, nsmul_eq_mul] at hh
    have h₂ := mul_nonneg hu.1 hh.1
    have h₃ := mul_le_mul_of_nonneg_left hh.2 hu.1
    have he (z : Z) :
        (∏ j ∈ insert i s, (1 - a j z)) = P z - a i z + a i z * (1 - P z) := by
      rw [Finset.prod_insert hi]
      unfold P
      ring
    simp only [he,Finset.expect_add_distrib,Finset.expect_sub_distrib,
      hm,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,pow_succ]
    obtain ⟨hl,hr⟩ := abs_le.mp ih
    change -_ ≤ (𝔼 z, P z) - _ at hl
    change (𝔼 z, P z) - _ ≤ _ at hr
    have h₄ := mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sq_nonneg u)
    apply abs_le.mpr
    constructor <;> linarith only [hl,hr,h₀,h₁,h₂,h₃,h₄,sq_nonneg u]

theorem density_via_units (R : Type) [CommRing R] [Fintype R] :
    1 - density R = (Nat.card Rˣ:ℝ) / Fintype.card R := by
  let e : Rˣ ≃ {x : R // IsUnit x} := {
    toFun := fun x => ⟨x,x.isUnit⟩
    invFun := fun x => x.property.unit
    left_inv := fun x => Units.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp) }
  have hs : (∑ x : R, (1 - bad x)) = (Nat.card Rˣ:ℝ) := by
    have h (x : R) : 1 - bad x = if IsUnit x then (1:ℝ) else 0 := by
      by_cases hx : IsUnit x <;> simp [bad,hx]
    simp only [h,Finset.sum_boole,Nat.card_congr e,Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [← hs,← Fintype.expect_eq_sum_div_card,Finset.expect_sub_distrib,Fintype.expect_const]
  rfl

theorem GoodPrime.estimate [NeZero p] [Fintype (ModRing K p)] {L : Maps}
    (h : GoodPrime L p) (b : Fin t → 𝓞 K) (ht : 2 ≤ t) :
    |(𝔼 z : Fin d → ZMod p,
        if ∀ j, IsUnit (residueForm p (b j) (L j) z) then (1:ℝ) else 0) -
      (1 - density (ModRing K p)) ^ t| ≤ (t:ℝ)^2 * density (ModRing K p)^2 := by
  let a (j : Fin t) (z : Fin d → ZMod p) := bad (residueForm p (b j) (L j) z)
  have hu (x : ModRing K p) : bad x ∈ Set.Icc (0:ℝ) 1 := by
    unfold bad
    split <;> simp
  have hd : density (ModRing K p) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Finset.expect_nonneg fun x _ => (hu x).1,
      Finset.expect_le Finset.univ_nonempty fun x _ => (hu x).2⟩
  have hm (j : Fin t) : (𝔼 z, a j z) = density (ModRing K p) := by
    let _ : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
    obtain ⟨k,hk⟩ := exists_ne j
    simpa only [mul_one,Fintype.expect_const,a,density] using h.pair b hk.symm bad (fun _ => 1)
  have hc (j k : Fin t) (hjk : j ≠ k) :
      (𝔼 z, a j z * a k z) = density (ModRing K p)^2 := by
    rw [sq]
    exact h.pair b hjk bad bad
  have hprod (z : Fin d → ZMod p) :
      (∏ j, (1 - a j z)) =
        if ∀ j, IsUnit (residueForm p (b j) (L j) z) then (1:ℝ) else 0 := by
    split
    · rename_i hx
      exact Finset.prod_eq_one fun j _ => by simp [a,bad,hx j]
    rename_i hx
    obtain ⟨j,hj⟩ := not_forall.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [a,bad,hj])
  simpa only [hprod,Finset.card_univ,Fintype.card_fin] using
    pairwise_error Finset.univ a hd (fun _ _ => hu _) hm hc

end SarnakK.PrimeClasses.Kai
