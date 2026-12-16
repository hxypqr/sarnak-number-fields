module

public import SarnakK.DyadicLevels

/-!
# Selecting a substantial prime piece

Weighting a first-level pairing by the reciprocal mass of the first
prime set cancels its normalization. Maximizing the weighted excess
over a threshold then gives simultaneous control of the correlation
and the mass of a single fibre.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

theorem first_mass_cancel (P : Finset (𝓞 K)) (n : 𝓞 K)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) :
    (realMass P : ℂ) * orderedMass P 1 n =
      ∑ p ∈ P, if p ∣ n then (1 : ℂ) else 0 := by
  rw [orderedMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p h => ?_
  have hn : mass P ≠ 0 := by
    rw [← realMass_cast]
    exact_mod_cast (realMass_pos ⟨p,h⟩ hp).ne'
  rw [realMass_cast, orderedMass]
  split
  · exact mul_div_cancel₀ _ hn
  · exact mul_zero _

theorem first_mass_pair (P Q S : Finset (𝓞 K)) (F : Test)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hf : ∀ n ∉ S, F n = 0) :
    realMass P * totalPair P Q 1 F =
      ∑ p ∈ P, ∑ n ∈ S, ((weight .liouville n : ℂ) * orderedMass Q 1 n *
        F n / normN n * (if p ∣ n then (1 : ℂ) else 0)).re := by
  rw [totalPair_eq P Q 1 F S hf, Finset.sum_comm]
  have hh : ∀ a : ℝ, ∀ z : ℂ, a * z.re = ((a : ℂ) * z).re := by
    intro a z
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hh, harmonic, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.re_sum, ← Finset.mul_sum, ← first_mass_cancel P n hp, level]
  congr 1
  ring

/-- For any partition of the first prime window, some single piece carries
both a large share of the reciprocal mass and a large pairing. -/
theorem substantial_fibre {ι : Type*} [DecidableEq ι] (f : 𝓞 K → ι)
    (P Q S : Finset (𝓞 K)) (F : Test)
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hf : ∀ n ∉ S, F n = 0) {u B : ℝ} (hu : 0 < u)
    (hbig : 2 * u ≤ totalPair P Q 1 F)
    (hbound : ∀ U : Finset (𝓞 K), U ⊆ P → U.Nonempty → totalPair U Q 1 F ≤ B) :
    ∃ i ∈ P.image f,
      let U := P.filter (fun p => f p = i)
      U.Nonempty ∧ u < totalPair U Q 1 F ∧
        u * realMass P ≤ ((P.image f).card : ℝ) * (realMass U * B) := by
  let I := P.image f
  let V (i : ι) := P.filter (fun p => f p = i)
  have hI : I.Nonempty := hne.image f
  have hsub (i : ι) : V i ⊆ P := Finset.filter_subset _ _
  have hn (i : ι) (hi : i ∈ I) : (V i).Nonempty := by
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨p,Finset.mem_filter.mpr ⟨h,rfl⟩⟩
  have hp' (i : ι) (p : 𝓞 K) (h : p ∈ V i) := hp p (hsub i h)
  have hm : ∀ p ∈ P, f p ∈ I := fun p h => Finset.mem_image_of_mem _ h
  have hmass : ∑ i ∈ I, realMass (V i) = realMass P :=
    Finset.sum_fiberwise_of_maps_to hm (fun p => 1 / ‖normN p‖)
  have hpair : ∑ i ∈ I, realMass (V i) * totalPair (V i) Q 1 F =
      realMass P * totalPair P Q 1 F := by
    rw [first_mass_pair P Q S F hp hf, ← Finset.sum_fiberwise_of_maps_to hm]
    exact Finset.sum_congr rfl fun i _ => first_mass_pair (V i) Q S F (hp' i) hf
  let g (i : ι) := realMass (V i) * (totalPair (V i) Q 1 F - u)
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image I g hI
  have hmP := realMass_pos hne hp
  have hx : u * realMass P ≤ (I.card : ℝ) * g i := by
    calc
      _ ≤ ∑ j ∈ I, g j := by
        simp only [g,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hpair,hmass]
        linarith only [mul_le_mul_of_nonneg_left hbig hmP.le]
      _ ≤ ∑ _j ∈ I, g i := Finset.sum_le_sum hmax
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have hmV := realMass_pos (hn i hi) (hp' i)
  have hg : 0 < g i := pos_of_mul_pos_right ((mul_pos hu hmP).trans_le hx) (Nat.cast_nonneg _)
  refine ⟨i,hi,hn i hi,sub_pos.mp (pos_of_mul_pos_right hg hmV.le),hx.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((sub_le_self _ hu.le).trans (hbound _ (hsub i) (hn i hi))) hmV.le) (Nat.cast_nonneg _)

/-- Uniform control on every nonempty part of a prime window uses the
variance of the second mark on the smaller annulus. -/
theorem first_pair_bound (P Q S : Finset (𝓞 K)) (F : Test)
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    (hf : (Function.support F).Finite) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hout : ∀ n ∉ S, lower P F n = 0)
    {M : ℝ} (hm : 0 < M)
    (hone : harmonicMoment S (fun _ => 1) ≤ M ^ 2)
    (herr : harmonicMoment S (fun n => orderedMass Q 1 n - 1) ≤ 1) :
    totalPair P Q 1 F ≤ 2 * (M + 1) * M := by
  have he := (energy_on_window _ S hout (norm_lower_le_one hne hp F hF)).trans hone
  have ho (n : 𝓞 K) (hn : n ∉ S) : (M⁻¹ • lower P F) n = 0 := by
    rw [Pi.smul_apply,hout n hn,smul_zero]
  have h := bottom_of_variance P Q S hm.le hone herr _ ho (energy_rescale _ hm he)
  rw [totalPair_scale, ← div_eq_inv_mul] at h
  rw [totalPair_lower P Q hp hq hd 0 F hf]
  exact ((div_lt_iff₀ hm).mp h).le

end SarnakK.PrimeTransfer
