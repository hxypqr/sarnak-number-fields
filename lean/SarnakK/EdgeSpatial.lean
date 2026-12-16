module

public import SarnakK.EdgeCorrelation
public import SarnakK.EdgeVolume

/-!
# Energy and separation estimates for graph smoothing kernels
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem diagonal_floor (hR : 4^2 < Real.exp R.step)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/8)
    {k : C(R.Torus,ℂ)} (hk : Kernel μ k) (hs : ∀ t, k t ≠ 0 → t ∈ R.ball r) :
    (32*r)⁻¹ ^ dK ≤ ∫ t, ‖blend μ k k t‖^2 ∂μ := by
  refine kernel_floor μ hk.blend_self (R.ball_open (4*r)).measurableSet ?_ (by positivity) ?_
  · intro z hz
    obtain ⟨a,b,ha,hb,rfl⟩ := blend_witness hz
    obtain ⟨u,hu,rfl⟩ := hs _ ha
    obtain ⟨v,hv,rfl⟩ := hs _ hb
    change ‖u.val-1‖ < r at hu
    change ‖v.val-1‖ < r at hv
    refine ⟨u*v,?_,map_mul R.project u v⟩
    exact (band_product (by linarith : r ≤ 1/2) hu.le hv.le).2.trans_lt (by linarith)
  · have h := R.ball_upper μ hR (by positivity : 0 < 4*r) (by linarith)
    rw [show 8*(4*r) = 32*r by ring] at h
    rw [inv_pow,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr h

omit [BorelSpace R.Torus] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem disjoint_corr {k : C(R.Torus,ℂ)} {B X r : ℝ} {x y : 𝓞 K}
    (hB : 0 < B) (hX : 0 < X) (hR : (B*4)^2 < Real.exp R.step)
    (hr : 0 < r) (hr' : r ≤ 1/2)
    (hx : x ∈ annulus K B X) (hy : y ∈ annulus K B X)
    (hd : 6*B*X*r < ‖arch K x - arch K y‖) (hs : ∀ t, k t ≠ 0 → t ∈ R.ball r) :
    autocorr μ k (R.point x) (R.point y) = 0 := by
  have h1 : (1:R.Torus) ∈ R.ball r :=
    ⟨1,by change ‖(1:V)-1‖ < r; simpa using hr,map_one _⟩
  have heq {G : Type} [Group G] (x y t : G) :
      x*(x⁻¹*t*1) = y*(y⁻¹*t*1) := by simp
  have h (t) : ‖k ((R.point x)⁻¹*t)‖ * ‖k ((R.point y)⁻¹*t)‖ = 0 := by
    by_cases hx' : k ((R.point x)⁻¹*t) = 0
    · simp [hx']
    by_cases hy' : k ((R.point y)⁻¹*t) = 0
    · simp [hy']
    exact False.elim (hd.not_ge (R.close_bound hB hX hR hr' hx hy (hs ((R.point x)⁻¹*t) hx') h1
      (hs ((R.point y)⁻¹*t) hy') h1 (heq (R.point x) (R.point y) t)))
  unfold autocorr
  simp_rw [h,integral_zero]

end SarnakK.PrimeTransfer.ArchPeriod
