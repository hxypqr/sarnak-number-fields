module

public import SarnakK.MitsuiWindows
public import SarnakK.BallEnclosure

/-!
# One supply for amplification and sampling

After the neighbourhood has been chosen, all scales use the same
open ball. Passing to a cofinal sequence does not alter its positive
logarithmic main term.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Filter Set Topology NumberField PrimeTransfer Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

structure BallSupply (K : Type) [Field K] [NumberField K] where
  r : ℝ
  pos : 0 < r
  small : r < 1
  inside : Metric.ball (1 : mixedEmbedding.mixedSpace K) r ⊆ dyadicWindow K
  T : ℕ → Finset (𝓞 K)
  full : FullBall T r
  count : LogPrimeAsymptotic T id
  inj : ∀ n, Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑(T n)
  bounds : ∀ n, ∀ p ∈ T n, Prime (Ideal.span {p}) ∧
    (Ideal.absNorm (Ideal.span {p}) : ℝ) ∈ Set.Icc
      (3/4 * (n : ℝ) ^ Module.finrank ℚ K) (5/4 * (n : ℝ) ^ Module.finrank ℚ K)

theorem MitsuiBalls.supply (h : MitsuiBalls K) {U : Set V} (hU : U ∈ 𝓝 (1 : V)) :
    ∃ A : BallSupply K, Metric.ball (1 : V) A.r ⊆ U := by
  obtain ⟨r,hr,h1,hs,T,hf,hl,_,hi,hb,_⟩ := h.choose (inter_mem hU (dyadicWindow_mem_nhds K))
  exact ⟨⟨r,hr,h1,hs.trans inter_subset_right,T,hf,hl,hi,hb⟩,hs.trans inter_subset_left⟩

variable (A : BallSupply K)

theorem BallSupply.lower : MitsuiLower A.T id atTop :=
  A.count.lower tendsto_id (L := 5/4) (by norm_num)
    (Eventually.of_forall fun n p hp => (A.bounds n p hp).2.2)

theorem BallSupply.scaled (n : ℕ) (p : 𝓞 K) (hp : p ∈ A.T n) :
    (n : ℝ)⁻¹ • arch K p ∈ dyadicWindow K :=
  A.inside ((A.full n p).mp hp).2.2

theorem BallSupply.gain : DyadicGain A.T :=
  dyadic_gain A.T A.lower A.scaled A.inj A.bounds

theorem BallSupply.cofinal {P : ℕ → ℕ} (hP : Tendsto P atTop atTop) :
    LogPrimeAsymptotic (A.T ∘ P) P := by
  obtain ⟨c,hc,ht⟩ := A.count
  exact ⟨c,hc,ht.comp hP⟩

theorem BallSupply.nonempty_tail :
    ∃ N : ℕ, ∀ n ≥ N, Nonempty ↥(A.T n) := by
  have h : ∀ᶠ n in atTop, 0 < Fintype.card ↥(A.T n) :=
    (A.lower.many tendsto_id).eventually (eventually_gt_atTop 0)
  exact eventually_atTop.1 (h.mono fun _ hn => Fintype.card_pos_iff.mp hn)

theorem BallSupply.enclosure (e : Coordinates K) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      n ≤ c*n+1 ∧ ((c*n+1 : ℕ) : ℝ) ≤ ((c : ℝ)+1) * n ∧
      A.T n ⊆ centredBox e ((c*n : ℕ) : ℝ) ∧
      ∀ y ∈ centredBox e ((c*n : ℕ) : ℝ), ∀ i, (e y i).natAbs < c*n+1 := by
  obtain ⟨c,hc,h⟩ := dyadic_centred e
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1 : ℕ)] with n hn hn'
  refine ⟨(Nat.le_mul_of_pos_left n hc).trans (Nat.le_succ _),?_,
    fun p hp => hn p (A.scaled _ p hp),?_⟩
  · have he : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    push_cast
    rw [add_mul,one_mul]
    exact add_le_add_right he _
  · intro y hy i
    have hi := (mem_centredBox e _ _).mp hy i
    rw [Nat.floor_natCast] at hi
    exact Nat.lt_succ_of_le hi

end SarnakK.Hecke
