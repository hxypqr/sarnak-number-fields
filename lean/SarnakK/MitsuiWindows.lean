module

public import SarnakK.PrimeBall
public import SarnakK.ConditionalWords

/-!
# The Mitsui input for exterior prediction

The radius is fixed after the required neighbourhood has been supplied.
The result preserves the complete list of generators, their logarithmic
asymptotic, and injectivity on principal ideals. It needs no uniform
estimate in the radius.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set Filter Topology Frequency PrimeTransfer OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

theorem MitsuiBalls.choose (h : MitsuiBalls K) {U : Set V} (hU : U ∈ 𝓝 (1 : V)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Metric.ball (1 : V) r ⊆ U ∧
    ∃ T : ℕ → Finset (𝓞 K), FullBall T r ∧ LogPrimeAsymptotic T id ∧
      MitsuiLower T id atTop ∧
      (∀ n, Set.InjOn (fun y : 𝓞 K => Ideal.span ({y} : Set (𝓞 K))) ↑(T n)) ∧
      (∀ n, ∀ y ∈ T n, Prime (Ideal.span {y}) ∧
        (Ideal.absNorm (Ideal.span {y}) : ℝ) ∈ Icc
          (3/4 * (n : ℝ) ^ Module.finrank ℚ K) (5/4 * (n : ℝ) ^ Module.finrank ℚ K)) ∧
      DyadicGain T := by
  obtain ⟨r,hr,h1,hsub,T,hT,hi,hn⟩ :=
    small_prime_ball (inter_mem hU (dyadicWindow_mem_nhds K))
  have hlog := h r hr h1 T hT
  have hl : MitsuiLower T id atTop := hlog.lower tendsto_id (L := 5/4) (by norm_num)
    (Eventually.of_forall fun n y hy => (hn n y hy).2)
  have hp (n : ℕ) (y : 𝓞 K) (hy : y ∈ T n) := ((hT n y).mp hy).2.1
  have hd (n : ℕ) (y : 𝓞 K) (hy : y ∈ T n) := (hsub ((hT n y).mp hy).2.2).2
  exact ⟨r,hr,h1,hsub.trans inter_subset_left,T,hT,hlog,hl,hi,
    fun n y hy => ⟨hp n y hy,hn n y hy⟩,
    dyadic_gain T hl hd hi (fun n y hy => ⟨hp n y hy,hn n y hy⟩)⟩

theorem MitsuiBalls.windows (h : MitsuiBalls K) : PrimeWindows K := by
  intro U hU
  obtain ⟨r,_,_,hs,T,hT,_,hl,hi,hp,hg⟩ := h.choose hU
  exact ⟨T,hl,fun n y hy => hs ((hT n y).mp hy).2.2,hi,hp,hg⟩

theorem MitsuiBalls.origin (h : MitsuiBalls K) : OriginRecovery K :=
  origin_of_prime_windows h.windows

end SarnakK.Hecke
