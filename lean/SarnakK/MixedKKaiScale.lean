module

public import SarnakK.MixedKKaiLattice
public import SarnakK.TimedBoxMass
public import SarnakK.BallEnclosure
public import SarnakK.PairClass

/-!
# Simultaneous normalization of the cube and the doubled singleton

The square in the singleton estimate is derived from the same comparison
with the model as all the other patterns.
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


open OrdinaryLaw

variable {R : ℝ} {M ε : ℝ}

theorem centered_embedding (e : Coordinates K) (R : ℝ) (hR : 1 ≤ ⌊R⌋₊) :
    PreservesDiff (centredBox e R) (reduceMod K (2*classScale R)).toAddMonoidHom := by
  apply preservesDiff_of_bound e _ (fun _ => -(⌊R⌋₊:ℤ)) (H:=2*⌊R⌋₊+1)
    (by unfold classScale; omega)
  intro x hx j
  have h := (mem_centredBox e R x).mp hx j
  omega

def mainValue (e : Coordinates K) (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) (R : ℝ) :=
  volume.real (classBody e w b R) * ((dedekindZeta_residue K)⁻¹ ^ S.card *
    (∏' p, latticeFactor K w S b p))

theorem centered_transfer (e : Coordinates K) (hm : 2 ≤ m)
    (hR : 1 ≤ ⌊R⌋₊) (w : ℕ) (S : Finset (Finset (Fin m)))
    (b : CubeSpace (𝓞 K) m) {g : 𝓞 K → ℝ} (hM : 1 ≤ M)
    (hf : ∀ x ∈ centredBox e R, |principalMangoldt x| ≤ M)
    (hg : ∀ x ∈ centredBox e R, |g x| ≤ M)
    (hε : (2:ℝ)^m * boxUniformity (centredBox e R) (2^m-1)
      (fun x => principalMangoldt x-g x) * (2:ℝ)^(dK*(m+1)) * M^(2^m-1) ≤ ε)
    (hmodel : |weighted (centredBox e R) w S b g - mainValue e w S b R| ≤
        ε * (classScale R:ℝ)^(dK*(m+1))) :
    |latticeSum K (centredBox e R) w S b - mainValue e w S b R| ≤
      (2*ε)*(classScale R:ℝ)^(dK*(m+1)) := by
  let : Fintype (ModRing K (2*classScale R)) := @Fintype.ofFinite _
    (modRing_finite K (by unfold classScale; omega))
  have h := lattice_transfer (centered_embedding e R hR) hm w S b hM hf hg
  set U := boxUniformity (centredBox e R) (2^m-1) (fun x => principalMangoldt x-g x)
  have h₀ : 0 ≤ U := boxUniformity_nonneg _
    (by have hp : 1 < (2:ℕ)^m := one_lt_pow₀ (by decide) (by omega); omega) _
  have hcard : (S.card:ℝ) ≤ (2:ℝ)^m := by
    have hc := Finset.card_le_univ S
    rw [Fintype.card_finset,Fintype.card_fin] at hc
    exact_mod_cast hc
  have hm₀ := zero_lt_one.trans_le hM
  have hn : 0 < (classScale R:ℝ) := by unfold classScale; positivity
  rw [card_modRing,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,← pow_mul,mul_pow] at h
  have hbound : |weighted (centredBox e R) w S b principalMangoldt -
      weighted (centredBox e R) w S b g| ≤ ε*(classScale R:ℝ)^(dK*(m+1)) := by
    refine h.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hε (by positivity))
  rw [two_mul,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hbound hmodel)

theorem square_loss {a b M ε : ℝ} (ha : |a| ≤ M) (he : |a-b| ≤ 2*ε)
    (hM : 1 ≤ M) (hε : ε ≤ 1) :
    |a^2-b^2| ≤ 8*ε*M := by
  have hε' := (abs_nonneg _).trans he
  have hb : |b| ≤ 3*M := by
    have h := abs_sub_le b a 0
    rw [sub_zero,sub_zero,abs_sub_comm] at h
    linarith
  rw [sq_sub_sq,abs_mul]
  have h' : |a+b| ≤ 4*M := (abs_add_le ..).trans (by linarith)
  nlinarith [mul_le_mul h' he (abs_nonneg _) (by linarith : 0 ≤ 4*M)]

theorem centered_scale (e : Coordinates K) (hm : 2 ≤ m)
    (hR : 1 ≤ ⌊R⌋₊) (w : ℕ) (b : CubeSpace (𝓞 K) m) {g : 𝓞 K → ℝ} (hM : 1 ≤ M)
    (hf : ∀ x ∈ centredBox e R, |principalMangoldt x| ≤ M)
    (hg : ∀ x ∈ centredBox e R, |g x| ≤ M)
    (hε : (2:ℝ)^m * boxUniformity (centredBox e R) (2^m-1)
      (fun x => principalMangoldt x-g x) * (2:ℝ)^(dK*(m+1)) * M^(2^m-1) ≤ ε)
    (hmodel : ∀ S : Finset (Finset (Fin m)),
      |weighted (centredBox e R) w S b g - mainValue e w S b R| ≤
        ε * (classScale R:ℝ)^(dK*(m+1)))
    {i : ℕ} (hi : 0 < i) (hsmall : 8*ε*M ≤ ((i:ℝ)⁻¹)^2) :
    KaiScale e i w b R := by
  have hn : 0 < (classScale R:ℝ) := by unfold classScale; positivity
  have hi' : ((i:ℝ)⁻¹)^2 ≤ (i:ℝ)⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hi))
      (by decide)
  have h₀ : 0 ≤ ε := by
    have h := boxUniformity_nonneg (centredBox e R)
      (by have hp : 1 < (2:ℕ)^m := one_lt_pow₀ (by decide) (by omega)
          omega : 0 < 2^m-1)
      (fun x => principalMangoldt x-g x)
    have hM₀ := zero_lt_one.trans_le hM
    exact le_trans (by positivity) hε
  have h₁ : 2*ε ≤ (i:ℝ)⁻¹ := by
    nlinarith [hsmall.trans hi',mul_le_mul_of_nonneg_left hM h₀]
  have h₂ : ε ≤ 1 := by
    linarith [inv_le_one_of_one_le₀ (by exact_mod_cast hi : 1 ≤ (i:ℝ))]
  have hs (S : Finset (Finset (Fin m))) :
      |latticeSum K (centredBox e R) w S b / (classScale R:ℝ)^(dK*(m+1)) -
        mainValue e w S b R / (classScale R:ℝ)^(dK*(m+1))| ≤ 2*ε := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (classScale R:ℝ)^(dK*(m+1))),
      div_le_iff₀ (by positivity)]
    exact centered_transfer e hm hR w S b hM hf hg hε (hmodel S)
  constructor
  · intro S _ _ _
    rw [sub_div]
    exact (hs S).trans h₁
  intro v _ _
  have hc : ((centredBox e R).card:ℝ)^(m+1) ≤ (classScale R:ℝ)^(dK*(m+1)) := by
    rw [centredBox_card,Nat.cast_pow,← pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (by unfold classScale; omega : 2*⌊R⌋₊+1 ≤ classScale R)) _
  have ha : |latticeSum K (centredBox e R) w {v} b / (classScale R:ℝ)^(dK*(m+1))| ≤ M := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (classScale R:ℝ)^(dK*(m+1))),
      div_le_iff₀ (by positivity),mul_comm]
    exact (weighted_single_bound _ w v b (zero_le_one.trans hM) hf).trans
      (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hM))
  have h := square_loss ha (hs {v}) hM h₂
  rw [mainValue,Finset.card_singleton,pow_one,div_pow,div_pow,mul_pow,mul_pow,
    ← sub_div,← pow_mul] at h
  rw [pairSum_eq,pairFactor_product]
  exact h.trans hsmall

end SarnakK.PrimeClasses.Kai
