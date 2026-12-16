module

public import SarnakK.TimedBoxMass
public import SarnakK.BallSupply

/-!
# One target measure for all the primes at scale n

The common box has side proportional to n. Its mass is therefore
a fixed constant times the principal norm scale. The supply can
still be restricted to any prescribed neighbourhood of one.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Filter Topology Metric MeasureTheory Frequency Hecke
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Y" => TimedOrbit K
local notation "M" => mixedEmbedding.mixedSpace K

structure UpperBox (e : Coordinates K) (Ω : Set V) (R : ℕ → ℝ) (U : Ultrafilter ℕ)
    (A : BallSupply K) where
  B : ℝ
  pos : 0 < B
  covers : ∀ n : ℕ, ∀ p ∈ A.T n, Ω ⊆ (timeMul e p) ⁻¹' closedBall (0 : V) (B * n)
  law : ℕ → FiniteMeasure Y
  samples : ∀ n : ℕ, TimedSamples e (closedBall (0 : V) (B * n)) R
    (U : Filter ℕ) (law n : Measure Y)

theorem upper_box (hm : MitsuiBalls K) (e : Coordinates K) (Ω : Set V)
    (hΩ : Bornology.IsBounded Ω) (R : ℕ → ℝ) (U : Ultrafilter ℕ)
    (hR : Tendsto R (U : Filter ℕ) atTop) {W : Set M} (hW : W ∈ 𝓝 (1 : M)) :
    ∃ A : BallSupply K, ball (1 : M) A.r ⊆ W ∧ Nonempty (UpperBox e Ω R U A) := by
  obtain ⟨D,hD,hb⟩ := hΩ.exists_pos_norm_le
  obtain ⟨G,hG,hg⟩ := timeMul_balance e
  obtain ⟨A,hA⟩ := hm.supply (inter_mem hW hG)
  have ht (n : ℕ) := timed_limit e (closedBall (0 : V) (3 * D * n))
    isBounded_closedBall R U hR
  choose ν hν hsup using ht
  refine ⟨A,hA.trans Set.inter_subset_left,⟨⟨3*D,by positivity,?_,ν,hν⟩⟩⟩
  intro n p hp x hx
  have hn := ((A.full n p).mp hp).1
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : arch K (n : 𝓞 K) = (n : ℝ) • (1 : M) := by
    rw [map_natCast,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_one]
  have hu : (n : ℝ)⁻¹ • arch K (n : 𝓞 K) ∈ G := by
    rw [he,inv_smul_smul₀ hn']
    exact mem_of_mem_nhds hG
  have hv := hg n hn n p hu (hA ((A.full n p).mp hp).2.2).2 x
  rw [timeMul_natCast,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hv
  rw [Set.mem_preimage,mem_closedBall,dist_zero_right]
  exact hv.trans (by nlinarith [mul_le_mul_of_nonneg_left (hb x hx) (Nat.cast_nonneg (α := ℝ) n)])

variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K} (L : UpperBox e Ω R U A)

theorem UpperBox.mass (hR : Tendsto R (U : Filter ℕ) atTop) {n : ℕ} (hn : 0 < n) :
    (L.law n : Measure Y).real Set.univ =
      (2 * L.B)^Module.finrank ℚ K * (n : ℝ)^Module.finrank ℚ K := by
  have ht := mul_pos L.pos (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  rw [(L.samples n).closedBox_mass ht hR,← mul_assoc,mul_pow (2 * L.B)]

theorem UpperBox.stationary (hR : Tendsto R (U : Filter ℕ) atTop) (n : ℕ) (i : 𝓞 K) :
    MeasurePreserving (timedShift e i) (L.law n : Measure Y) (L.law n : Measure Y) :=
  (L.samples n).stationary isBounded_closedBall
    ((convex_closedBall _ _).addHaar_frontier volume) hR i

end SarnakK.OrdinaryLaw
