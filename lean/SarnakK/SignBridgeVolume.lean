module

public import SarnakK.SignBridgeChain
public import SarnakK.SignBridgePadBound
public import SarnakK.AnnulusMoment

/-!
# Top-marked harmonic mass of active levels

Enclosing the annulus in one translated cube reduces its weighted
mass to a single uniform row bound. The estimate is uniform in the
radius once it exceeds the prime scale and the geometric threshold.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem volume_nonneg (T S : Finset (𝓞 K)) : 0 ≤ volume T S :=
  Finset.sum_nonneg fun _ _ => div_nonneg (markAt_nonneg _ _) (Nat.cast_nonneg _)

theorem volume_union (T S F : Finset (𝓞 K)) :
    volume T (S ∪ F) ≤ volume T S + volume T F := by
  refine (le_add_of_nonneg_right (volume_nonneg T (S ∩ F))).trans_eq ?_
  exact Finset.sum_union_inter

theorem volume_box (e : Coordinates K) {L R : ℝ} (hL : 0 < L) (hr : 0 < R)
    {z : 𝓞 K} {N : ℕ} {T : Finset (𝓞 K)} {M : ℝ}
    (hs : annulus K L R ⊆ (cube e N).image (fun i => z+i))
    (hm : (𝔼 i : ↥(cube e N), markAt T (z+i.val)) ≤ M) :
    volume T (annulus K L R) ≤ (N:ℝ)^dK * M / (R/L)^dK := by
  let f (n) : ℂ := Real.sqrt (markAt T n)
  have hf (n) : ‖f n‖^2 = markAt T n := by
    unfold f
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (markAt_nonneg _ _)]
  have hv : volume T (annulus K L R) = harmonicMoment (annulus K L R) f := by
    simp only [volume,harmonicMoment,hf,normN,Complex.norm_natCast,OrdinaryLaw.mass]
  rw [hv]
  refine (harmonicMoment_box e hL hr hs f).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [Finset.sum_image (add_right_injective z).injOn,← Finset.sum_coe_sort]
  simp only [hf]
  have hN : (N:ℝ)^dK = Fintype.card ↥(cube e N) := by
    rw [Fintype.card_coe,card_cube,Nat.cast_pow]
  rw [hN]
  exact (Fintype.card_mul_expect (fun i : ↥(cube e N) => markAt T (z+i.val))).symm.trans_le
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))

theorem volume_annulus (e : Coordinates K) (Q : BallSupply K) {L : ℝ} (hL : 1 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ P : ℕ in atTop, ∀ᶠ R : ℝ in atTop,
      volume (Q.T P) (annulus K L R) ≤ M := by
  obtain ⟨B,hb,hbox⟩ := outer_mark_box e hL
  obtain ⟨G,hg,hmean⟩ := markAt_mean_larger e Q
  have hG := zero_lt_one.trans_le hg
  have hl := zero_lt_one.trans hL
  refine ⟨(B*L)^dK * G,by positivity,?_⟩
  filter_upwards [hmean] with P hp
  filter_upwards [hbox,eventually_ge_atTop (P:ℝ),eventually_gt_atTop 0] with R hs hP hr
  obtain ⟨z,N,hn,hN,ht⟩ := hs
  refine (volume_box e hl hr ht (hp N (Nat.cast_le.mp (hP.trans hn)) z)).trans ?_
  rw [mul_div_right_comm,← div_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hG.le
  rw [div_le_iff₀ (by positivity : 0 < R / L)]
  exact hN.trans_eq (by field_simp)

theorem volume_three {T S : Finset (𝓞 K)} {L R₁ R₂ R₃ M : ℝ}
    (h : S ⊆ annulus K L R₁ ∪ annulus K L R₂ ∪ annulus K L R₃)
    (h₁ : volume T (annulus K L R₁) ≤ M)
    (h₂ : volume T (annulus K L R₂) ≤ M)
    (h₃ : volume T (annulus K L R₃) ≤ M) :
    volume T S ≤ 3*M :=
  (volume_mono T h).trans ((volume_union _ _ _).trans
    ((add_le_add ((volume_union _ _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring)))

end SarnakK.WeightedDescent.Harmonic
