module

public import SarnakK.MixedKKaiCube

/-!
# Generalized von Neumann transfer on a centred finite box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


variable {H : Type} [CommRing H] [Fintype H]
    {B : Finset (𝓞 K)} {ρ : 𝓞 K →+ H}

def cornerSum (B : Finset (𝓞 K)) (v : Finset (Fin m)) (f : 𝓞 K → ℝ)
    (g : Finset (Fin m) → 𝓞 K → ℝ) : ℝ :=
  ∑ x ∈ cubesIn B m, f (cubeVertex B m x v) *
    ∏ u ∈ Finset.univ.erase v, g u (cubeVertex B m x u)

omit [NumberField K] in
theorem corner_expect (hB : PreservesDiff B ρ) (v : Finset (Fin m))
    (f : 𝓞 K → ℝ) (g : Finset (Fin m) → 𝓞 K → ℝ) :
    (𝔼 y : CubeSpace H m, extendZero B ρ (fun t => (f t:ℂ)) (vertex H v y) *
      ∏ u ∈ Finset.univ.erase v, extendZero B ρ (fun t => (g u t:ℂ)) (vertex H u y)) =
    ((cornerSum B v f g / (Fintype.card H:ℝ)^(m+1):ℝ):ℂ) := by
  let F (u : Finset (Fin m)) : 𝓞 K → ℂ :=
    if u = v then fun t => (f t:ℂ) else fun t => (g u t:ℂ)
  have he (u : Finset (Fin m)) (hu : u ∈ Finset.univ.erase v) :
      F u = fun t => (g u t:ℂ) := ite_eq_right (Finset.ne_of_mem_erase hu)
  rw [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_natCast,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow,← pow_succ']
  congr 1
  refine Eq.trans ?_ ((mixed_extension hB F).trans ?_)
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    rw [show F v = fun t => (f t:ℂ) from ite_eq_left rfl]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun u hu => by rw [he u hu])
  rw [cornerSum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  rw [show F v = fun t => (f t:ℂ) from ite_eq_left rfl]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun u hu => by rw [he u hu])

omit [NumberField K] in
theorem corner_unity (hB : PreservesDiff B ρ) (v : Finset (Fin m)) (hm : 0 < m)
    (f : 𝓞 K → ℝ) (g : Finset (Fin m) → 𝓞 K → ℝ)
    (hg : ∀ u x, x ∈ B → |g u x| ≤ 1) :
    |cornerSum B v f g| ≤ boxUniformity B (2^m-1) f * (Fintype.card H:ℝ)^(m+1) := by
  have h := finite_corner_bound v hm (extendZero B ρ (fun t => (f t:ℂ)))
    (fun u => extendZero B ρ (fun t => (g u t:ℂ)))
    (fun u => extendZero_norm_le _ (fun t ht => by
      rw [Complex.norm_real,Real.norm_eq_abs]; exact hg u t ht))
  rw [corner_expect hB,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (Fintype.card H:ℝ)^(m+1))] at h
  have hp : 1 < (2:ℕ)^m := one_lt_pow₀ (by decide) hm.ne'
  have h₁ := gowersPower_extendZero_le_boxUniformity hB (2^m-1-1) f
  rw [show 2^m-1-1+1 = 2^m-1 by omega] at h₁
  apply (div_le_iff₀ (by positivity)).mp
  exact le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^(2^m-1) ≠ 0)
    (boxUniformity_nonneg B (by omega) f) (h.trans h₁)

omit [NumberField K] in
theorem corner_bound (hB : PreservesDiff B ρ) (v : Finset (Fin m)) (hm : 0 < m)
    (f : 𝓞 K → ℝ) (g : Finset (Fin m) → 𝓞 K → ℝ)
    {M : ℝ} (hM : 0 < M) (hg : ∀ u x, x ∈ B → |g u x| ≤ M) :
    |cornerSum B v f g| ≤
      boxUniformity B (2^m-1) f * (Fintype.card H:ℝ)^(m+1) * M^(2^m-1) := by
  have h := corner_unity hB v hm f (fun u t => g u t / M) (fun u t ht => by
    rw [abs_div,abs_of_pos hM,div_le_one hM]; exact hg u t ht)
  have he : cornerSum B v f (fun u t => g u t / M) = cornerSum B v f g / M^(2^m-1) := by
    unfold cornerSum
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_div_distrib,Finset.prod_const,mul_div_assoc']
    simp [Fintype.card_finset]
  rw [he,abs_div,abs_of_nonneg (by positivity : 0 ≤ M^(2^m-1))] at h
  exact (div_le_iff₀ (by positivity)).mp h

end SarnakK.PrimeClasses.Kai
