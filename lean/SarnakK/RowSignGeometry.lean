module

public import SarnakK.SignBridgeProbes
public import SarnakK.RaisingBridgeMetric

/-!
# Geometry and correlation of the actual shifted prime rows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

open NumberField Hecke PrimeTransfer OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

/-- At lower side h each divided residue word has order h^d points
and lies in a fixed multiple of the h-box, uniformly in the prime scale. -/
theorem slice_geometry (e : Coordinates K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : BallSupply K) (P h : ℕ), C ≤ h →
      ∀ p ∈ A.T P, ∀ r : LatticeClass p,
        ((h:ℝ)/C)^dK ≤ ((sliceSupport (cube e (P*h)) p r).card : ℝ) ∧
        ∀ x ∈ sliceSupport (cube e (P*h)) p r, ∀ j, |(e x j : ℝ)| ≤ C*h := by
  obtain ⟨c,hc,hl⟩ := slice_cube_lower e 0
  obtain ⟨M,hM,hu⟩ := row_diameter e
  let C := max 1 (max c M)
  have h₁ : 1 ≤ C := le_max_left _ _
  have h₂ : c ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,h₁,?_⟩
  intro A P h hh p hp r
  have hP := ((A.full P p).mp hp).1
  have hp' : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (A.bounds P p hp).1.ne_zero
  constructor
  · have ht : c * P ≤ ((P*h : ℕ) : ℝ) := by
      rw [Nat.cast_mul,mul_comm c]
      exact mul_le_mul_of_nonneg_left (h₂.trans hh) (by positivity)
    have hb := hl A P (P*h) ht p hp r
    rw [Nat.cast_mul,show (P:ℝ)*h/(c*P) = h/c by field_simp,
      Nat.zero_add,mul_one] at hb
    have he (B : Finset (𝓞 K)) : (cubesIn B 0).card ≤ B.card := by
      exact (Finset.card_le_univ _).trans (by simp)
    exact (pow_le_pow_left₀ (div_nonneg (by positivity) (hc.le.trans h₂))
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc h₂) dK).trans
      (hb.trans (Nat.cast_le.mpr (he _)))
  · let d : ↥(A.T P) := ⟨p,hp⟩
    rw [sliceSupport_image _ (A.T P) d r hp']
    intro x hx j
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    have hd := hu (h := h) hP hp' (fun φ => (scaled_arch_bounds hP (A.scaled P p hp) φ).1)
    have hw := rowDisplacement_bound (fun w : ↥(cube e (P*h)) => w.val) p r
      (centredBox e (M*h)) hd (v := v.val) v.property
    rw [raw_centred e (by positivity)] at hw
    have hj := (norm_le_pi_norm _ j).trans hw
    rw [Real.norm_eq_abs] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _))

theorem strong_slice {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k N : ℕ}
    {P : Finset (𝓞 K)} {F : ↥(cube e N) → ℂ} {t : ℝ} {d : ↥P} {r : PrimeAlphabet P d}
    (hd : d.val ≠ 0) (hs : strong (cubeClasses e P N) (cutRows e S k P N) F t d r) :
    ∃ g ∈ S, ∃ q : Fin k → LinearCut K, t * ((sliceSupport (cube e N) d.val r).card : ℝ) <
      |(∑ x ∈ sliceSupport (cube e N) d.val r,
        extendWord F (slicePoint (cube e N) d.val r x) *
          conj (if ∀ i, cutAt (q i) x then g x else 0)).re| := by
  obtain ⟨_,⟨f,⟨g,hg,q,hq⟩,rfl⟩,hm⟩ := hs
  refine ⟨g,hg,q,?_⟩
  rw [sliceSupport_image _ P d r hd,Finset.card_image_of_injective _
    (sliceShift_injective _ P d r),Finset.card_univ,
    Finset.sum_image (sliceShift_injective _ P d r).injOn,Complex.re_sum]
  rw [score_comm,score,size] at hm
  refine hm.trans_eq (congrArg abs (Finset.sum_congr rfl ?_))
  intro v _
  rw [← hq,slicePoint_shift,extendWord,dite_eq_left v.val.property]
  simp only [Function.comp_apply,sliceWord,dot,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    mul_neg,sub_neg_eq_add]

end SarnakK.PrimeTransfer.MarkWave
