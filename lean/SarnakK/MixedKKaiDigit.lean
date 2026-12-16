module

public import SarnakK.MixedKKaiOne
public import SarnakK.PlaneKLieInverseTheorem

/-!
# Exact lifting of the centered-box prime error to a single interval

A translated integral box is first moved to the positive orthant. Its
mixed-radix code preserves all differences of differences. The interval
lift is supported on the image of that code.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke Hecke.CoordinateInverse
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


variable {G : Type} [AddCommGroup G]

def digitLift (B : Finset G) (ρ : G →+ ℤ) (f : G → ℝ) (n : ℤ) :=
  (extendZero B ρ (fun x => (f x : ℂ)) n).re

theorem digitLift_bounded {B : Finset G} {ρ : G →+ ℤ} {f : G → ℝ} (hf : ∀ x ∈ B, |f x| ≤ 1) (n : ℤ) :
    |digitLift B ρ f n| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  exact extendZero_norm_le (fun x => (f x:ℂ)) (fun x hx => by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hf x hx) _

theorem digitLift_pairing {B : Finset G} {ρ : G →+ ℤ}
    (hB : PreservesDiff B ρ) {N : ℕ} (hρ : ∀ x ∈ B, ρ x ∈ intSegment N)
    (f : G → ℝ) (w : ℤ → ℂ) :
    (∑ t ∈ intSegment N, (digitLift B ρ f t:ℂ) * w t) =
      ∑ x ∈ B, (f x : ℂ) * w (ρ x) := by
  calc
    _ = ∑ t ∈ B.image ρ, (digitLift B ρ f t:ℂ) * w t := by
      symm
      refine Finset.sum_subset (Finset.image_subset_iff.mpr hρ) fun t _ ht => ?_
      have hz : extendZero B ρ (fun x => (f x : ℂ)) t = 0 := by
        by_contra hn
        exact ht (Finset.mem_image.mpr (extendZero_support hn))
      simp [digitLift,hz]
    _ = _ := by
      rw [Finset.sum_image hB.injOn]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [digitLift,extendZero_apply hB _ hx,Complex.ofReal_re]

omit [NumberField K] in
theorem raw_parameters (B : Finset (𝓞 K)) (f : 𝓞 K → ℝ) (m : ℕ) :
    boxRaw B m f =
      ∑ z ∈ (cubesIn B m).image (parameters K B), ∏ v, f (vertex (𝓞 K) v z) := by
  rw [Finset.sum_image (parameters_inj K B).injOn]
  rfl

omit [NumberField K] in
theorem raw_translate (B : Finset (𝓞 K)) (f : 𝓞 K → ℝ) (m : ℕ)
    (a : 𝓞 K) (M : ℝ) :
    boxRaw B m (fun x => f (x+a) / M) =
      boxRaw (B.image (·+a)) m f / M^(2^m:ℕ) := by
  let B' := B.image (·+a)
  let D (C : Finset (𝓞 K)) := (cubesIn C m).image (parameters K C)
  let v : CubeSpace (𝓞 K) m := (a,0)
  have he (s) : vertex (𝓞 K) s v = a := by simp [vertex,v]
  have hz (z : CubeSpace (𝓞 K) m) : z + v ∈ D B' ↔ z ∈ D B := by
    unfold D
    rw [parameter_image,parameter_image]
    simp only [map_add,he,B',Finset.mem_image,add_left_inj,exists_eq_right]
  have hd : D B' = (D B).image (· + v) := by
    ext z
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨z-v,(hz _).mp (by simpa using h),sub_add_cancel _ _⟩
    intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (hz x).mpr hx
  rw [raw_parameters,raw_parameters]
  change _ = (∑ z ∈ D B', ∏ s, f (vertex (𝓞 K) s z)) / _
  rw [hd,Finset.sum_image (add_left_injective v).injOn,Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [map_add,he,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_finset,Fintype.card_fin]

def codeLength (K : Type) [Field K] [NumberField K] (H : ℕ) :=
  (4*H)^Module.finrank ℚ K

def digitInput (e : Coordinates K) (H : ℕ) (a : 𝓞 K) (M : ℝ) (f : 𝓞 K → ℝ) (n : ℤ) :=
  digitLift (cube e H) (digitMap e H) (fun x => f (x+a)/M) (n-1)

theorem digit_raw (e : Coordinates K) {H : ℕ} (hH : 0 < H)
    (a : 𝓞 K) (M : ℝ) (f : 𝓞 K → ℝ) {m : ℕ} (hm : 0 < m) :
    let I := intSegment (codeLength K H)
    ((cubesIn I m).card:ℝ) * boxUniformity (positiveInterval (codeLength K H)) m
      (digitInput e H a M f) ^ (2^m:ℕ) =
      boxRaw ((cube e H).image (·+a)) m f / M^(2^m:ℕ) := by
  intro I
  let F (x : 𝓞 K) := f (x+a)/M
  have hb : 0 < codeLength K H := by unfold codeLength; positivity
  have h := interval_normalization (digit_preserves e hH) hb
    (fun _ hx => digit_mem e hH hx) m hm F
  rw [← raw_translate]
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (fun u : ℝ => ((cubesIn I m).card:ℝ) * u^(2^m:ℕ))
      (uniformity_shift (codeLength K H) m (digitLift (cube e H) (digitMap e H) F)).symm
  rw [boxUniformity_pow _ hm,mul_div_cancel₀ _ (by
    have hp : 0 < (cubesIn (cube e H) m).card := by
      have hu := cubesIn_scale_le e m H hH
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hu
      exact (show 0 < H^(dK*(m+1)) by positivity).not_ge hu
    positivity)]
  rfl

end SarnakK.PrimeClasses.Kai
