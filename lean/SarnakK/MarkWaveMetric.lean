module

public import SarnakK.MarkWaveGaugeProducts
public import SarnakK.MarkWaveBundle

/-!
# Regularity of every initial clipped bundle test

The estimate is on group representatives, before taking the
quotient. A product has the same coordinate section bound as its
factors.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Lifting Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {u v : ℕ}

def CompactGauge.boundedSection (a : CompactGauge X u) :
    let _ := a.toGauge.metric
    SectionBound X.lattice (Fintype.card X.I) u := by
  let _ := a.toGauge.metric
  let f (x : X.Cosets) := (a.lift x).choose
  let c := Fintype.equivFin X.I
  let t (x : X.Cosets) := X.coord (f x) ∘ c.symm
  have hf (x) : ‖X.coord (f x)‖ ≤ 1 := (a.lift x).choose_spec.2
  refine ⟨f,fun x => (a.lift x).choose_spec.1,t,?_,?_⟩
  · intro x
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    exact (norm_le_pi_norm (X.coord (f x)) (c.symm i)).trans (hf x)
  intro x y
  refine (a.toGauge.delta_le _ _).trans ((a.small _ _ (hf x) (hf y)).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  simpa only [t,Pi.sub_apply,Function.comp_apply,Equiv.symm_apply_apply]
    using norm_le_pi_norm (t x - t y) (c j)

namespace SignalGauge

variable {Z : GroupPath e} {Y : GroupSignal e} {N k r : ℕ} {P : Finset (𝓞 K)}

def joint (a : SignalGauge Z.toGroupSignal u) (b : SignalGauge Y u) :
    CompactGauge (Z.space.product Y.space) u := a.toCompactGauge.product b.toCompactGauge

theorem joint_motion (a : SignalGauge Z.toGroupSignal u) (b : SignalGauge Y u)
    {z : ℂ} (hz : ‖z‖ = 1) (x y : Z.space.G × Y.space.G) :
    |dot (z * Y.read x.2) (Z.read x.1) - dot (z * Y.read y.2) (Z.read y.1)| ≤
      4 * (a.joint b).size (x*y⁻¹) := by
  refine (dot_dist _ _ (Z.unit _) (by rw [norm_mul,hz,one_mul]; exact Y.unit _)).trans ?_
  rw [← mul_sub,norm_mul,hz,one_mul]
  let M := (a.joint b).size (x*y⁻¹)
  have ha : a.size (x.1*y.1⁻¹) ≤ M := le_max_left _ _
  have hb : b.size (x.2*y.2⁻¹) ≤ M := le_max_right _ _
  have h₁ := (a.speed x.1 y.1).trans (mul_le_mul_of_nonneg_left ha (by norm_num))
  have h₂ := (b.speed x.2 y.2).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  exact (add_le_add h₂ h₁).trans_eq (show 2*M+2*M=4*M by ring)

theorem regular (a : SignalGauge Z.toGroupSignal u) (b : SignalGauge Y u)
    (hk : k ≤ v) (hv : 4 ≤ v) :
    let _ : PseudoMetricSpace (Z.space.G × Y.space.G) := (a.joint b).toGauge.metric
    ∀ F ∈ (Z.problem Y r k P N).tests, Regular e N v (Z.bundle Y r).Γ F := by
  intro inst
  rintro _ ⟨_,⟨z,hz,B,rfl⟩,rfl⟩
  refine ⟨?_,1,by decide,by omega,k,hk,B,?_⟩
  · intro i x
    refine (dot_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (Z.unit _)).trans ?_)
    split
    · rw [norm_mul,hz,one_mul]
      exact Y.unit _
    simp
  intro i j _ hc x y
  let f (x : Z.space.G × Y.space.G) := dot (z * Y.read x.2) (Z.read x.1)
  have h₀ : (∀ l,cutAt (B l) i.val) ↔ (∀ l,cutAt (B l) j.val) := forall_congr' hc
  simp only [Fibre.evaluate,h₀]
  split
  · have h := (a.joint b).toGauge.maximal (f := f) (L := 4) (by norm_num)
      (fun x y => by rw [Real.dist_eq]; exact a.joint_motion b hz x y) x y
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul (by exact_mod_cast hv) (le_add_of_nonneg_left (norm_nonneg _))
      (dist_nonneg (x := x) (y := y)) (Nat.cast_nonneg _))
  simp only [dot,Complex.zero_re,Complex.zero_im,zero_mul,sub_self,abs_zero]
  positivity

end SignalGauge
end SarnakK.PrimeTransfer.MarkWave
