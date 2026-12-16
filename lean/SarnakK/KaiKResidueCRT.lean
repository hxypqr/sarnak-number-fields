module

public import SarnakK.KaiKResidueSaving
public import SarnakK.MixedKKaiAverage

/-!
# Joint distribution of an arbitrary modulus and the coprime sieve primes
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

variable {I : Type} [Fintype I] {p : I → ℕ} [∀ i, Fintype (ModRing K (p i))]

def classes (q : ℕ) (p : I → ℕ) (x : R) :
    ModRing K q × (∀ i, ModRing K (p i)) :=
  (reduceMod K q x,fun i => reduceMod K (p i) x)

theorem classes_bijective [Fintype (ModRing K q)] (e : Coordinates K) (z : R)
    (hq : 0 < q) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hc : ∀ i, ¬ p i ∣ q) :
    Function.Bijective (fun t : ↥(cube e (q*∏ i, p i)) => classes q p (z+t.val)) := by
  have hd : q.Coprime (∏ i, p i) := Nat.coprime_prod_right_iff.mpr fun i _ =>
    ((hp i).coprime_iff_not_dvd.mpr (hc i)).symm
  have hc' : IsCoprime (q:R) ((∏ i, p i : ℕ):R) := by
    simpa only [map_natCast] using hd.isCoprime.map (Int.castRingHom R)
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro t u h
    have h₁ : (q:R) ∣ z+t.val - (z+u.val) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg Prod.fst h))
    have h₂ := (coordinate_class K hp hi (z+t.val) (z+u.val)).mp
      (fun i => congrFun (congrArg Prod.snd h) i)
    obtain ⟨r,hr⟩ := h₂
    have h₃ := hc'.mul_dvd h₁ ⟨r,sub_eq_iff_eq_add'.mpr hr⟩
    apply (cube_reduction_bijective e (Nat.mul_pos hq
      (Finset.prod_pos fun i _ => (hp i).pos))).1
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      (by simpa only [Nat.cast_mul,add_sub_add_left_eq_sub] using h₃))
  rw [Fintype.card_coe,card_cube,Fintype.card_prod,card_modRing,Fintype.card_pi,mul_pow]
  simp only [card_modRing,Finset.prod_pow]

theorem classes_sum (e : Coordinates K) (z a : R)
    (hq : 0 < q) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hc : ∀ i, ¬ p i ∣ q) (f : ∀ i, ModRing K (p i) → ℝ) :
    (∑ t ∈ cube e (q*∏ i, p i),
      if (q:R) ∣ (z+t)-a then ∏ i, f i (reduceMod K (p i) (z+t)) else 0) =
      ((↑(q*∏ i, p i : ℕ):ℝ)^dK)*((q:ℝ)^dK)⁻¹ * ∏ i, 𝔼 y, f i y := by
  let : Fintype (ModRing K q) := @Fintype.ofFinite _ (modRing_finite K hq)
  let g (x : ModRing K q × (∀ i, ModRing K (p i))) :=
    if x.1 = reduceMod K q a then ∏ i, f i (x.2 i) else (0:ℝ)
  have he : ∀ x : R, ((q:R) ∣ x-a) ↔ reduceMod K q x = reduceMod K q a :=
    fun _ => Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq.symm
  rw [← Finset.sum_attach,← expect_prod_coords f,Fintype.expect_eq_sum_div_card]
  change (∑ t : ↥(cube e (q*∏ i, p i)), _) = _
  rw [Fintype.sum_bijective _ (classes_bijective e z hq hp hi hc) _ g (by
    intro t
    simp only [g,classes,he]),Fintype.sum_prod_type]
  simp only [g,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Fintype.card_pi,card_modRing,Finset.prod_pow,
    Nat.cast_mul,Nat.cast_pow]
  have hm : 0 < (↑(∏ i, p i:ℕ):ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (hp i).pos)
  rw [mul_pow]
  field_simp

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
