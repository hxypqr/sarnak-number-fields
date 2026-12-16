module

public import SarnakK.BallSupply

/-!
# Arbitrarily narrow subwindows of the late prime supply

The number of returns in a jump is fixed before choosing this window.
The same radius therefore works for every exponent used in the jump.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology Frequency PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

theorem BallSupply.shrink (A : BallSupply K) (h : MitsuiBalls K)
    {r : ℝ} (hr : 0 < r) (hs : r ≤ A.r) :
    ∃ H : BallSupply K, H.r = r ∧ ∀ n, H.T n ⊆ A.T n := by
  let T (n : ℕ) := (A.T n).filter
    (fun y => (n : ℝ)⁻¹ • arch K y ∈ Metric.ball (1 : V) r)
  have ht (n : ℕ) : T n ⊆ A.T n := Finset.filter_subset _ _
  have hb := Metric.ball_subset_ball (x := (1 : V)) hs
  have hf : FullBall T r := by
    intro n y
    unfold T
    rw [Finset.mem_filter,A.full n y]
    exact ⟨fun hy => ⟨hy.1.1,hy.1.2.1,hy.2⟩,
      fun hy => ⟨⟨hy.1,hy.2.1,hb hy.2.2⟩,hy.2.2⟩⟩
  have h₁ := hs.trans_lt A.small
  exact ⟨⟨r,hr,h₁,hb.trans A.inside,T,hf,h r hr h₁ T hf,
    fun n => (A.inj n).mono (ht n),fun n p hp => A.bounds n p (ht n hp)⟩,rfl,ht⟩

theorem BallSupply.narrow (A : BallSupply K) (h : MitsuiBalls K) {a : ℝ} (ha : 1 < a) :
    ∃ H : BallSupply K, H.r ≤ A.r ∧ ∀ n, H.T n ⊆ annulus K a n := by
  let U : Set V := {x | ∀ v : InfinitePlace K,
    mixedEmbedding.normAtPlace v x ∈ Set.Ioo (1/a) a}
  have hu : U ∈ 𝓝 (1 : V) := by
    have hw (v : InfinitePlace K) :
        mixedEmbedding.normAtPlace v ⁻¹' Set.Ioo (1/a) a ∈ 𝓝 (1 : V) := by
      apply (mixedEmbedding.continuous_normAtPlace v).continuousAt.preimage_mem_nhds
      rw [map_one]
      exact Ioo_mem_nhds ((div_lt_one (zero_lt_one.trans ha)).mpr ha) ha
    have hv : ∀ᶠ x in 𝓝 (1 : V), ∀ v ∈ (Finset.univ : Finset (InfinitePlace K)),
        mixedEmbedding.normAtPlace v x ∈ Set.Ioo (1/a) a :=
      (eventually_all_finset _).mpr fun v _ => hw v
    exact mem_of_superset hv fun _ hx v => hx v (Finset.mem_univ v)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨H,hH,_⟩ := A.shrink h (lt_min hr A.pos) (min_le_right _ _)
  refine ⟨H,hH.le.trans (min_le_right _ _),?_⟩
  intro n p hp
  obtain ⟨hn,_,hp'⟩ := (H.full n p).mp hp
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hsmall := hsub (Metric.ball_subset_ball (hH.le.trans (min_le_left _ _)) hp')
  refine mem_annulus.mpr fun φ => ?_
  have hw := hsmall (InfinitePlace.mk φ)
  change mixedEmbedding.normAtPlace (InfinitePlace.mk φ)
    ((n : ℝ)⁻¹ • mixedEmbedding K (p : K)) ∈ Set.Ioo (1/a) a at hw
  rw [mixedEmbedding.normAtPlace_smul,abs_of_pos (inv_pos.mpr hn'),
    mixedEmbedding.normAtPlace_apply,InfinitePlace.apply,← div_eq_inv_mul] at hw
  refine ⟨?_,(div_le_iff₀ hn').mp hw.2.le⟩
  have hh := (le_div_iff₀ hn').mp hw.1.le
  rwa [div_mul_eq_mul_div,one_mul] at hh

end SarnakK.Hecke
