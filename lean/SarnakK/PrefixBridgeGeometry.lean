module

public import SarnakK.PrefixBridgeDesign
public import SarnakK.LawEntropyBuild

/-!
# Geometry of the fitted prefix stage

All constants entering the storage budget are chosen before the
seed, the slot layout and the prime scales. The upper scale may be
different for each candidate suffix.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory Metric Hecke CellLaw PrimeTransfer Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

structure PrefixCaps (e : Coordinates K) (c t : ℝ) : Prop where
  count : PrefixIdealBound K c
  c_one : 1 ≤ c
  t_one : 1 ≤ t
  period : 2*c ≤ t
  atom : 2 * (dK : ℝ) * Real.log 4 ≤ t
  ratio : prefixSeedRatio K ≤ t
  factor : prefixFactor e ≤ t
  tiles : ((tiles e (prefixLength e + 1)).card : ℝ) ≤ t
  volume : (2:ℝ)^dK ≤ t

theorem prefix_caps (e : Coordinates K) : ∃ c t, PrefixCaps e c t := by
  obtain ⟨c,hc,h⟩ := prefix_ideal_count K
  let t := max (max (max 1 (2*c)) (max (2*(dK:ℝ)*Real.log 4) (prefixSeedRatio K)))
    (max (max (prefixFactor e) ((tiles e (prefixLength e + 1)).card : ℝ)) (2^dK))
  refine ⟨c,t,h,hc,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [t,le_max_iff]

variable {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {P : BallSupply K}
    {S : EntropySlots K} {B : Type} [Fintype B] {r : B → Ideal (𝓞 K)}
    {F : PrefixFrame S.ideals r} {T A : ℝ}
    (L : UpperBox e Ω R U P) (Z : PrefixDesign e S F T A)
    {c t H W ε : ℝ} (D : PrefixCaps e c t)

include Z D in
theorem PrefixDesign.norm (h : ∀ j, A*S.spanSize j ≤ H) (u) :
    (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ t*H :=
  (Z.shape u).trans (mul_le_mul D.ratio ((Z.fits _).trans (h _)) (F.positive _).le
    (zero_le_one.trans D.t_one))

include Z D in
set_option maxHeartbeats 1800000 in
theorem PrefixDesign.geometry {N : ℕ} (hn : 0 < N)
    (htop : ∀ p ∈ P.T N, ∀ x : Fin dK → ℝ, ‖timeMul e p x‖ ≤ 3*(N : ℝ)*‖x‖)
    (hseed : PrefixSmooth F.c (H^3))
    (h : ∀ j, A*S.spanSize j ≤ H)
    (hH : 1 ≤ H) (hW : 1 ≤ W)
    (h2 : (2 : ℝ)^dK ≤ H^3) (ht : t*H ≤ H^3) (hsep : H^3 ≤ (N : ℝ)^dK / 2)
    (hε : 0 ≤ ε) (hm : Function.Injective r)
    (hlaw : ∀ s j, F.p s j = slotWeights (S.I s) (S.x s) j)
    (hvar : F.variance ≤ ε) (hmiss : F.missing ≤ ε) :
    EntropyGeometry L S F N Z.k (fun j => Z.side j N) (prefixLength e) c t H W ε := by
  have hf := Z.norm D h
  have hx : H^3 < 3/4*(N : ℝ)^dK := by
    linarith only [hsep,show 0 < (N : ℝ)^dK by positivity]
  obtain ⟨hp,hc⟩ := F.top_coprime P hseed (fun u => (hf u).trans ht) hx
  refine ⟨hn,h2.trans_lt hx,htop,hp,hc,D.count,D.c_one,D.t_one,hH,hW,hε,hm,hf,Z.pos,
    Z.bound,?_,?_,D.tiles,fun j => Z.length j N hn,?_,hlaw,hvar,hmiss⟩
  · exact fun j => (Z.time j).2.trans
      (mul_le_mul_of_nonneg_right D.factor (F.positive j).le)
  · exact mul_nonneg (by norm_num) (mul_nonneg
      (zero_le_one.trans (prefix_balancing e).choose_spec.1)
      (zero_le_one.trans (prefixSeedRatio_one K)))
  · intro j
    exact (Z.upper j N hn).2.trans (mul_le_mul D.volume
      (mul_le_mul_of_nonneg_left (h j) (by positivity))
      (mul_nonneg (by positivity) (zero_le_one.trans (Z.large j))) (zero_le_one.trans D.t_one))

end SarnakK.OrdinaryLaw
