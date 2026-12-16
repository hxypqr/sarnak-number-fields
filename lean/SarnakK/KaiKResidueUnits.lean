module

public import SarnakK.KaiKResidueFactors

/-!
# Reduced residue classes and the prime support of a modulus
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw LocalFactor
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
variable {e : Coordinates K} {N l q M k Q : ℕ} {z t : 𝓞 K}

theorem unit_iff (q : ℕ) (a : R) : IsUnit (reduceMod K q a) ↔ IsCoprime a (q:R) := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
    have he : reduceMod K q (a*c) = reduceMod K q 1 := by
      rw [map_mul,map_one]
      exact hb
    obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    exact ⟨c,-d,by linear_combination hd⟩
  rintro ⟨c,d,h⟩
  refine isUnit_iff_exists_inv.mpr ⟨reduceMod K q c,?_⟩
  rw [←map_mul,←map_one (reduceMod K q)]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-d,by linear_combination h⟩)

theorem unit_factors (hq : 0 < q) (a : R) :
    IsUnit (reduceMod K q a) ↔ ∀ p ∈ q.primeFactors, IsUnit (reduceMod K p a) := by
  simp only [unit_iff]
  constructor
  · exact fun h p hp => h.of_isCoprime_of_dvd_right
      (Nat.cast_dvd_cast (Nat.mem_primeFactors.mp hp).2.1)
  intro h
  have he : ∏ p ∈ q.primeFactors, p^q.factorization p = q :=
    Nat.prod_factorization_pow_eq_self hq.ne'
  conv_rhs => rw [←he,Nat.cast_prod]
  exact IsCoprime.prod_right fun p hp => by rw [Nat.cast_pow]; exact (h p hp).pow_right

theorem unit_avoid (hq : 0 < q) (a : R) :
    (∏ p ∈ q.primeFactors, (1-localBad p a)) =
      if IsUnit (reduceMod K q a) then 1 else 0 := by
  split
  · rename_i h
    exact Finset.prod_eq_one fun p hp => by
      simp [localBad,(Nat.mem_primeFactors.mp hp).1,bad,(unit_factors hq a).mp h p hp]
  rename_i h
  have h' := mt (unit_factors hq a).mpr h
  push Not at h'
  obtain ⟨p,hp,he⟩ := h'
  exact Finset.prod_eq_zero hp (by simp [localBad,(Nat.mem_primeFactors.mp hp).1,bad,he])

theorem expect_push {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (π : A →+ B) (h : Function.Surjective π) (F : B → ℝ) :
    (𝔼 x, F (π x)) = 𝔼 y, F y := by
  have he (b : B) : (𝔼 x, F (π x + b)) = 𝔼 x, F (π x) := by
    obtain ⟨a,rfl⟩ := h b
    exact Fintype.expect_equiv (Equiv.addRight a) _ _ fun x => by simp
  calc
    _ = 𝔼 b, 𝔼 x, F (π x + b) := by simp only [he,Fintype.expect_const]
    _ = _ := by
      rw [Finset.expect_comm]
      have h' (x : A) : (𝔼 b, F (π x + b)) = 𝔼 y, F y :=
        Fintype.expect_equiv (Equiv.addLeft (π x)) _ _ fun _ => rfl
      simp only [h',Fintype.expect_const]

theorem unit_density {S : Type} [CommRing S] [Fintype S] [Fintype Sˣ] :
    (𝔼 x : S, if IsUnit x then (1:ℝ) else 0) = (Fintype.card Sˣ:ℝ) / Fintype.card S := by
  let f : {x : S // IsUnit x} ≃ Sˣ :=
    { toFun := fun x => x.property.unit
      invFun := fun u => ⟨u.val,u.isUnit⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Units.ext rfl }
  rw [Fintype.expect_eq_sum_div_card,← Fintype.card_congr f,Fintype.card_subtype,
    ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
