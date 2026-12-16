module

public import SarnakK.CharBridgeLow
public import SarnakK.CharBridgeOrdered
public import SarnakK.CharBridgeLoss

/-!
# Low-frequency bound for the second factor of the marked transform

The prime list may contain any subset of a dyadic reservoir. No
coprimality assumption between the small marks and the residue modulus
is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set Filter PrimeTransfer SarnakK.ColourMatrix
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

def secondFactor (P : Finset (𝓞 K)) (j : ℕ) (F : 𝓞 K → ℂ)
    (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (W : C(V, ℂ)) (Y : ℝ) :=
  (∑' x, orderedMass P j x * phaseWeight F σ t W Y x) / ((Y^dK : ℝ) : ℂ)

set_option maxHeartbeats 1500000 in
theorem low_secondFactor (H : Hypothesis K)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ m j : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {b : ℕ}, 0 < b → (b : ℝ) ≤ (Real.log X)^m →
      ∀ η : MulChar (labelRing K b) ℂ, ∀ F : 𝓞 K → ℂ, EigenResidue η F →
      ∀ σ : ↥(normOne K) →ₜ* Circle, LowGrowth b σ L C ((Real.log X)^m) →
      ∀ t : ℝ, 1 + |t| ≤ (Real.log X)^m →
      ∀ Y : ℝ, 0 < Y → X ≤ Y^2 →
      ∀ P : Finset (𝓞 K), P.Nonempty → (∀ p ∈ P, Prime (Ideal.span {p})) →
      (∀ p ∈ P, elemNorm p ≤ (Real.log X)^(2*dK)) →
        ‖secondFactor P j F σ t W Y‖ ≤ X^(-(dK:ℝ)/64) := by
  obtain ⟨A,L,hA,hL,ha⟩ := signed_angular H W hW hw hr hs hC
  refine ⟨L,hL,?_⟩
  intro m j
  filter_upwards [marked_low_cost m (inverseDegree C) dK j Module.finrank_pos A hA,
    eventually_gt_atTop (1:ℝ)] with X hx hX
  intro b hb hb' η F hF σ hσ t ht Y hY hXY P hn hp hnorm
  obtain ⟨τ,χ,D,_,hτ,hray,hg⟩ := ha hb η F hF σ
  obtain ⟨B,T,hB,hT,hBT,h⟩ := hσ τ hτ χ D hray
  have hp' : 0 ≤ B*T := zero_le_one.trans (one_le_mul_of_one_le_of_one_le hB hT)
  let M := A * (b : ℝ)^(3*dK) * (B*T)^inverseDegree C * (1 + |t|)^(inverseDegree C + 2)
  have hm : 0 ≤ M := by unfold M; positivity
  have hf : Function.HasFiniteSupport (phaseWeight F σ t W Y) :=
    (element_finite_support W hW hY).subset (fun x hx hz => hx (by rw [phaseWeight,hz,mul_zero]))
  have hv := pow_pos hY dK
  have hbase (a : 𝓞 K) (ha' : a ≠ 0) :
      ‖∑' x, phaseWeight F σ t W Y (a*x)‖ ≤ M * (Y^dK / elemNorm a)^(15/16:ℝ) := by
    rw [phaseWeight_mul_sum F σ t W hY]
    exact hg hB hT h t hY ha'
  have hz := ordered_bound hn hp hf hm hv (pow_pos (Real.log_pos hX) (2*dK))
    hnorm hbase j 1 one_ne_zero
  simp only [one_mul,elemNorm_one,div_one] at hz
  rw [secondFactor,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
  exact marked_normalize (zero_lt_one.trans hX) hY hXY
    (hz.trans (hx Y b (B*T) t hY hXY (Nat.cast_nonneg _) hp' hb' hBT ht))

end SarnakK.Hecke
