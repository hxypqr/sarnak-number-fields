module

public import SarnakK.RealizeKPairIncrements

/-!
# Polynomial control of the left error on the comparison region
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev SimLift OrdinaryLaw Lifting Lifting.Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D q r a b u l : ℕ}
    {h : NilSize M s D} {L : SkewLaw r} {π : M.G → (Fin r → ℝ) × ℝ}
local notation "dK" => Module.finrank ℚ K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

def horizontalPower (n s a b : ℕ) :=
  variationPower (s*(s*s)) n (rowPower s a) (stepPower s a b)

def centralPower (n s a b u : ℕ) :=
  variationPower (s*(s*s)) n (rowPower s a) (centerStep (stepPower s a b) u
    (horizontalPower n s a b))

def projectedPower (n s a b u : ℕ) := max (horizontalPower n s a b) (centralPower n s a b u)

theorem LinearQuotient.growth (T : LinearQuotient h L q (D^a) π)
    (hd : CompareReady K p.dim s D) (hb : 0 < b) (hl : D^b ≤ l)
    {ε : 𝓞 K → M.G} (hε : CharSteps e M l (D^b) ε) (h₀ : ‖M.law.coord (ε 0)‖ ≤ 1)
    (hL : L.scale ≤ (D:ℝ)^u) {F : PathV}
    (hF : PolyPair (s*(s*s)) F) (he : ∀ t, F (rawTime e t) = π (ε t)) :
    TwoStep.Small (Metric.closedBall (0 : V) ((D:ℝ)^13*l))
      ((D:ℝ)^projectedPower dK s a b u) F := by
  have hD := hd.basic.ready.two
  have hD' : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hl' : D ≤ l := (Nat.le_self_pow hb.ne' _).trans hl
  have he₀ : F 0 = π (ε 0) := by simpa only [map_zero] using he 0
  have hv (x : V) (hx : ‖x‖ ≤ (D:ℝ)^13*l) :
      ‖(F x).1‖ ≤ (D:ℝ)^horizontalPower dK s a b := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply variation (e := e) hD hd.degree hd.basic.rank hl' (hF.1 i) _ _ hx
    · rw [he₀]
      exact (T.first i).bound T.qpos hd.basic.ready h₀
    simp only [he]
    exact T.increments hd.basic hl hε i
  have hx' (t) (ht : PositiveBox e l t) : ‖(π (ε t)).1‖ ≤ (D:ℝ)^horizontalPower dK s a b := by
    rw [← he]
    exact hv _ (ht.raw.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hD')))
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  refine ⟨(hv _ hx).trans (pow_le_pow_right₀ hD' (le_max_left _ _)),?_⟩
  refine le_trans ?_ (pow_le_pow_right₀ hD' (le_max_right _ _))
  apply variation (e := e) hD hd.degree hd.basic.rank hl' hF.2 _ _ hx
  · rw [he₀]
    exact T.second.bound T.qpos hd.basic.ready h₀
  simp only [he]
  exact T.center_increments hd.basic hl hε hL hx'

def productPower (v u : ℕ) := (1+v)+(u+v*2)+1

theorem small_product (L : SkewLaw r) (hD : 2 ≤ D) (hL : L.scale ≤ (D:ℝ)^u)
    {X : Type} {S : Set X} {F G : X → (Fin r → ℝ) × ℝ}
    (hF : TwoStep.Small S ((D:ℝ)^a) F) (hG : TwoStep.Small S ((D:ℝ)^a) G) :
    TwoStep.Small S ((D:ℝ)^productPower a u)
      (fun t => TwoStep.mul L.B (F t) (TwoStep.inverse (G t))) := by
  have he := TwoStep.small_product (by positivity) L.pos L.bound hF (TwoStep.small_inverse hG)
  have hh : 2 * (D:ℝ)^a + L.scale * ((D:ℝ)^a)^2 ≤ (D:ℝ)^productPower a u := by
    refine le_trans ?_ (add_power hD (1+a) (u+a*2))
    rw [pow_add (D:ℝ) 1,pow_one,pow_add (D:ℝ) u,pow_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by positivity))
      (mul_le_mul_of_nonneg_right hL (by positivity))
  exact fun t ht => ⟨(he t ht).1.trans hh,(he t ht).2.trans hh⟩

end SarnakK.PrimeTransfer.MarkWave.NilPair
