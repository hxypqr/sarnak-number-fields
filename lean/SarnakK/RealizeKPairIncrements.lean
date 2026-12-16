module

public import SarnakK.RealizeKPairVariation
public import SarnakK.RealizeKPairIntegral

/-!
# Projected increments in the comparison law

The horizontal component adds. The scalar central increment has one
extra term involving the already estimated horizontal component.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev SimLift OrdinaryLaw Lifting Lifting.Interpolation Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D q r a b k l : ℕ}
    {h : NilSize M s D} {L : SkewLaw r} {π : M.G → (Fin r → ℝ) × ℝ}
local notation "dK" => Module.finrank ℚ K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

structure CompareReady (K : Type) [Field K] [NumberField K] (n s D : ℕ) : Prop where
  basic : ClassReady K n s D
  degree : s*(s*s) + 1 ≤ D
  sample : sampleDen s ≤ D
  fixed : fixedDen n s ≤ D

theorem compare_ready (K : Type) [Field K] [NumberField K] (n s : ℕ) :
    ∀ᶠ D in atTop, CompareReady K n s D := by
  filter_upwards [class_ready K n s,eventually_ge_atTop (s*(s*s)+1),
    eventually_ge_atTop (sampleDen s),eventually_ge_atTop (fixedDen n s)] with D h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

def stepPower (s a b : ℕ) := rowPower s a + 1 + b

theorem RowAt.step (e : Coordinates K) {f : M.G → ℝ} (hf : RowAt h q (D^a) f)
    (hq : 0 < q) (hd : ClassReady K p.dim s D) (hl : D^b ≤ l)
    {x : M.G} (hx : ‖M.law.coord x‖ ≤ (D^b:ℕ) / (l:ℝ)) :
    |f x| ≤ (D:ℝ)^stepPower s a b / l := by
  have hD : 0 < D := Nat.lt_of_succ_le (le_trans (by decide) hd.ready.two)
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr ((pow_pos hD _).trans_le hl)
  have hu := hx.trans ((div_le_one hl').mpr (Nat.cast_le.mpr hl))
  refine (hf.small e hq hd.ready hd.lip hu).trans
    ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_)
  rw [stepPower,← mul_div_assoc,Nat.cast_pow,pow_add (D:ℝ) _ b]

theorem LinearQuotient.increments (T : LinearQuotient h L q (D^a) π)
    (hd : ClassReady K p.dim s D) (hl : D^b ≤ l)
    {ε : 𝓞 K → M.G} (hε : CharSteps e M l (D^b) ε) (i : Fin r) :
    Increments e l ((D:ℝ)^stepPower s a b) (fun t => (π (ε t)).1 i) := by
  intro t ht j hj
  have hs := (T.first i).step e T.qpos hd hl (hε t ht j hj)
  simpa only [T.map_mul,T.map_inv,TwoStep.mul,TwoStep.inverse,Pi.add_apply,Pi.neg_apply,
    sub_eq_add_neg] using hs

def centerStep (m a k : ℕ) := m + (a+m+k) + 1

theorem center_step (L : SkewLaw r) (hd : 2 ≤ D) (hL : L.scale ≤ (D:ℝ)^a)
    {x y : (Fin r → ℝ) × ℝ} (hy : ‖y.1‖ ≤ (D:ℝ)^k)
    (hx : ‖x.1‖ ≤ (D:ℝ)^b/l) (hz : |x.2| ≤ (D:ℝ)^b/l) :
    |(TwoStep.mul L.B x y).2 - y.2| ≤ (D:ℝ)^centerStep b a k / l := by
  have hcross : |L.B x.1 y.1| ≤ (D:ℝ)^(a+b+k) / l := by
    refine (L.bound _ _).trans ?_
    refine (mul_le_mul (mul_le_mul hL hx (norm_nonneg _) (by positivity)) hy
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← mul_div_assoc,div_mul_eq_mul_div,← pow_add,← pow_add]
  have he : (TwoStep.mul L.B x y).2 - y.2 = x.2 + L.B x.1 y.1 := by
    simp only [TwoStep.mul]; ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add hz hcross).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (add_power hd _ _) (Nat.cast_nonneg _)

theorem LinearQuotient.center_increments (T : LinearQuotient h L q (D^a) π)
    (hd : ClassReady K p.dim s D) (hl : D^b ≤ l)
    {ε : 𝓞 K → M.G} (hε : CharSteps e M l (D^b) ε)
    {u : ℕ} (hL : L.scale ≤ (D:ℝ)^u)
    (hb : ∀ t, PositiveBox e l t → ‖(π (ε t)).1‖ ≤ (D:ℝ)^k) :
    Increments e l ((D:ℝ)^centerStep (stepPower s a b) u k) (fun t => (π (ε t)).2) := by
  intro t ht j hj
  have hx := hε t ht j hj
  let x := ε (t+timeBasis e j) * (ε t)⁻¹
  have h₁ : ‖(π x).1‖ ≤ (D:ℝ)^stepPower s a b/l := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (T.first i).step e T.qpos hd hl hx
  have hc := center_step L hd.ready.two hL (hb t ht) h₁ (T.second.step e T.qpos hd hl hx)
  rw [← T.map_mul,show x * ε t = ε (t+timeBasis e j) by unfold x; group] at hc
  exact hc

end SarnakK.PrimeTransfer.MarkWave.NilPair
