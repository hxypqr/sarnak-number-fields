module

public import SarnakK.RaisingBridgeTupleLoss
public import SarnakK.RaisingBridgeTupleMax
public import SarnakK.RaisingBridgeMetric

/-!
# Changing one prime-power residue on a box of the prime scale

Each relevant fibre contains only a bounded number of sites. After
clipping at W, changing the whole prime-power residue can therefore
change the mean by at most a constant times W divided by the volume.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

namespace Ordered

variable {P : Finset (𝓞 K)} {J : ℕ}

variable {e : Coordinates K} {C W : ℝ} {h : ℕ}

def RowBound (e : Coordinates K) (P : Finset (𝓞 K)) (h : ℕ) (C : ℝ) : Prop :=
  ∀ p : ↥P, ∀ x : 𝓞 K, ((Finset.univ.filter fun v : ↥(cube e h) =>
    x+v.val ∈ principalRow P p).card : ℝ) ≤ C

theorem row_bound (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 0 < h → ∀ A : Hecke.BallSupply K,
      ∀ P ⊆ A.T h, RowBound e P h C := by
  obtain ⟨M,_,hM⟩ := row_diameter e
  let D := centredBox e M
  refine ⟨D.card+1,by positivity,?_⟩
  intro h hh A P hp p x
  let V := Finset.univ.filter fun v : ↥(cube e h) => x+v.val ∈ principalRow P p
  by_cases hn : V.Nonempty
  · obtain ⟨w,hw⟩ := hn
    have hd (v) (hv : v ∈ V) : p.val ∣ v.val-w.val := by
      have ht := (principalRow P p).sub_mem (Finset.mem_filter.mp hv).2
        (Finset.mem_filter.mp hw).2
      rw [add_sub_add_left_eq_sub] at ht
      exact Ideal.mem_span_singleton.mp ht
    have hz := (prime_sign (A.bounds _ p.val (hp p.property)).1).1
    have hl (φ : K →+* ℂ) :=
      (scaled_arch_bounds hh (A.scaled _ p.val (hp p.property)) φ).1
    have hr := hM (h := 1) hh hz hl
    rw [Nat.mul_one,Nat.cast_one,mul_one] at hr
    have ht : V.card ≤ D.card := by
      refine Finset.card_le_card_of_injOn (fun v => quotient p.val (v.val-w.val))
        (fun v hv => hr v w (hd v hv)) ?_
      intro v hv v' hv' he
      obtain ⟨b,hb⟩ := hd v hv
      obtain ⟨b',hb'⟩ := hd v' hv'
      dsimp only at he
      rw [hb,hb',quotient_mul hz,quotient_mul hz] at he
      exact Subtype.ext (sub_left_injective (hb.trans ((congrArg (p.val*·) he).trans hb'.symm)))
    exact (Nat.cast_le.mpr ht).trans (le_add_of_nonneg_right zero_le_one)
  change (V.card : ℝ) ≤ _
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,Nat.cast_zero]
  positivity

theorem RowBound.indicator (hr : RowBound e P h C) (p : ↥P) (x : 𝓞 K) :
    ∑ v : ↥(cube e h), (if x+v.val ∈ principalRow P p then (1:ℝ) else 0) ≤ C := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact hr p x

theorem clipped_change (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hi : Coprime P)
    (hw : 0 ≤ W) (hr : RowBound e P h C) (p : ↥P)
    (z y : Profile P J) (he : ∀ j, j ≠ p → z j = y j) :
    (𝔼 v : ↥(cube e h), |clipped P J W (representative hi z + v.val) -
      clipped P J W (representative hi y + v.val)|) ≤ 2*C*W/(h:ℝ)^dK := by
  let x := representative hi z
  let x' := representative hi y
  have hchange (j : ↥P) (hj : j ≠ p) : x-x' ∈ (principalRow P j)^J := by
    have ha := congrFun (profile_rep hi z) j
    have hb := congrFun (profile_rep hi y) j
    exact Ideal.Quotient.eq.mp (ha.trans ((he j hj).trans hb.symm))
  let b (a : 𝓞 K) (v : ↥(cube e h)) := if a+v.val ∈ principalRow P p then (1:ℝ) else 0
  have hd (v : ↥(cube e h)) :
      |clipped P J W (x+v.val)-clipped P J W (x'+v.val)| ≤ (b x v+b x' v)*W := by
    obtain ⟨ha,hb⟩ := clipped_bounds P J hw (x+v.val)
    obtain ⟨hc,hd⟩ := clipped_bounds P J hw (x'+v.val)
    unfold b
    by_cases h₁ : x+v.val ∈ principalRow P p
    · rw [ite_eq_left h₁]
      split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [ite_eq_right h₁]
    by_cases h₂ : x'+v.val ∈ principalRow P p
    · rw [ite_eq_left h₂]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have he' := resample_invariance (J := J) hp hi p
        (fun j hj => by rw [add_sub_add_right_eq_sub]; exact hchange j hj) h₁ h₂
      simp only [ite_eq_right h₂,clipped,he',sub_self,abs_zero,add_zero,zero_mul,le_refl]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,card_cube,Nat.cast_pow]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum (fun v _ => hd v)).trans ?_)
    (by positivity)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,two_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add (hr.indicator p x) (hr.indicator p x')) hw

end Ordered
end SarnakK.PrimeTransfer
