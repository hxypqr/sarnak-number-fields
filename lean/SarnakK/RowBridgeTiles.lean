module

public import SarnakK.RowBridgeSquares
public import SarnakK.TiledCodes

/-!
# Comparing the enlarged loss to a fixed sum of sliding losses

Use Euclidean division to assign every site in the enlarged box
to a tile. The word in each tile is chosen from its own translated
sample. No consistency or independence between the words is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {W : ℕ → Set (ℤ → ℂ)} {M : ℝ} {L : UpperBox e Ω R U A}

theorem sum_tiles_le (e : Coordinates K) {P : ℕ} (hp : 0 < P) (hm : 0 ≤ M)
    (g : 𝓞 K → ℝ) (f : 𝓞 K → 𝓞 K → ℝ)
    (hf : ∀ a i, 0 ≤ f a i)
    (hg : ∀ x ∈ centredBox e (M * P), g x = f (address e P x) (position e P x)) :
    (∑ x ∈ centredBox e (M * P), g x) / (cube e P).card ≤
      ∑ a ∈ tiles e M, 𝔼 i ∈ cube e P, f a i := by
  let coord (x : 𝓞 K) := (address e P x, position e P x)
  have he : Function.Injective coord := by
    intro x y h
    have h₁ : address e P x = address e P y := congrArg Prod.fst h
    have h₂ : position e P x = position e P y := congrArg Prod.snd h
    exact (tile_reassemble e P x).symm.trans (by rw [h₁,h₂,tile_reassemble])
  have hs : (centredBox e (M * P)).image coord ⊆ tiles e M ×ˢ cube e P := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨tile_address e hp hm hx,tile_position e hp x⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => f z.1 z.2) hs
    (fun z _ _ => hf _ _)
  rw [Finset.sum_image he.injOn,Finset.sum_product] at h
  simp only [Finset.expect_eq_sum_div_card,← Finset.sum_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ h) (Nat.cast_nonneg _)
  exact (Finset.sum_congr rfl hg).le

def blockTerm (e : Coordinates K) (T : Finset (𝓞 K)) (ν : Measure Y)
    (w : 𝓞 K → ℝ) (y : Y) (i : 𝓞 K) : ℝ :=
  let u := w i + clipped ν 0 (timedShift e i y)
  traceWeight e T (timedShift e i y) * (u^2 + |u|)

theorem blockTerm_nonneg (e : Coordinates K) (T : Finset (𝓞 K)) (ν : Measure Y)
    (w : 𝓞 K → ℝ) (y : Y) (i : 𝓞 K) : 0 ≤ blockTerm e T ν w y i :=
  mul_nonneg (traceWeight_nonneg _ _ _) (add_nonneg (sq_nonneg _) (abs_nonneg _))

theorem blockTerm_bound (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ)
    (ν : Measure Y) (w : 𝓞 K → ℝ) (y : Y) {δ : ℝ} (hδ : 0 < δ) :
    (𝔼 i ∈ cube e P, blockTerm e T ν w y i) ≤
      (1 + δ⁻¹) * blockSquare e T P ν w y + δ * blockLoad e T P y := by
  unfold blockSquare blockLoad
  rw [Finset.mul_expect,Finset.mul_expect,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun i _ => ?_
  let u := w i + clipped ν 0 (timedShift e i y)
  let a := traceWeight e T (timedShift e i y)
  have hu : |u| ≤ δ⁻¹ * u^2 + δ := by
    rw [← sub_le_iff_le_add,le_inv_mul_iff₀ hδ]
    nlinarith only [sq_abs u,sq_nonneg (|u| - δ),sq_nonneg δ,sq_nonneg u]
  change a * (u^2 + |u|) ≤ (1 + δ⁻¹) * (a * u^2) + δ * a
  linarith only [mul_le_mul_of_nonneg_left hu
    (show 0 ≤ a from traceWeight_nonneg _ _ _)]

variable (Z : BlockFit L)

def BlockFit.tileCost (M : ℝ) (n : ℕ) (y : Y) : ℝ :=
  ∑ a ∈ tiles e M, Z.penalty n (timedShift e (Z.D.P n • a) y)

theorem BlockFit.tileCost_nonneg (M : ℝ) (n : ℕ) (y : Y) : 0 ≤ Z.tileCost M n y :=
  Finset.sum_nonneg fun _ _ => Z.penalty_nonneg _ _

theorem BlockFit.tileCost_mean (hR : Tendsto R (U : Filter ℕ) atTop) (M : ℝ) (n : ℕ) :
    Integrable (Z.tileCost M n) (sampleLaw L Z.D n) ∧
    (∫ y, Z.tileCost M n y ∂sampleLaw L Z.D n) =
      (tiles e M).card * ∫ y, Z.penalty n y ∂sampleLaw L Z.D n := by
  let g := Z.penalty n
  let μ := sampleLaw L Z.D n
  let f (a : 𝓞 K) (y : Y) := g (timedShift e (Z.D.P n • a) y)
  have hs := sample_stationary L Z.D hR n
  have hg := Z.penalty_finite hR n
  have hi (a) : Integrable (f a) μ := (hs _).integrable_comp_of_integrable hg
  have he (a) : (∫ y, f a y ∂μ) = ∫ y, g y ∂μ := by
    have ht := hs (Z.D.P n • a)
    have ha : AEStronglyMeasurable g (μ.map (timedShift e (Z.D.P n • a))) :=
      ht.map_eq.symm ▸ hg.aestronglyMeasurable
    have h := integral_map ht.measurable.aemeasurable ha
    rw [ht.map_eq] at h
    exact h.symm
  refine ⟨integrable_finsetSum _ (f := f) (fun a _ => hi a),?_⟩
  change (∫ y, ∑ a ∈ tiles e M, f a y ∂μ) = _
  rw [integral_finsetSum _ (f := f) (fun a _ => hi a)]
  simp only [he,Finset.sum_const,nsmul_eq_mul,g,μ]

theorem BlockFit.tileCost_small (hR : Tendsto R (U : Filter ℕ) atTop) (M : ℝ) :
    Tendsto (fun n => ∫ y, Z.tileCost M n y ∂sampleLaw L Z.D n) atTop (𝓝 0) := by
  have ht := (Z.penalty_small hR).const_mul ((tiles e M).card : ℝ)
  rw [mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => (Z.tileCost_mean hR M n).2.symm)

end SarnakK.OrdinaryLaw
