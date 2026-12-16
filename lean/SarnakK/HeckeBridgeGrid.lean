module

public import SarnakK.HeckeBridgePeriod
public import SarnakK.HeckeBridgeSample
public import SarnakK.BoxResidue

/-!
# One translated-box count controls every pair of residue profiles

For a nonempty fibre, subtract any of its grid indices. The resulting
points are distinct members of the joint ideal in a translated cube.
Thus even a subset of the grid admits the required upper sampling law.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField RecordFit
open scoped Classical

variable {Ω X : Type} [Fintype Ω] [Fintype X] [Nonempty X]

theorem weighted_fibres (w : Ω → ℝ) (z : Ω → X) {B W : ℝ}
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hw : ∀ i, 0 ≤ w i) (h : ∀ i, w i ≤ W)
    (hc : ∀ t, (Fintype.card X : ℝ) * (Finset.univ.filter (fun i => z i = t)).card ≤ B) :
    BlockSample w z (W*B) := by
  refine ⟨mul_nonneg hW hB,hw,?_⟩
  intro t
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card X)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (hc t) hW)

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

omit [Fintype X] [Nonempty X] [NumberField K] in
theorem translated_fibre (T : Finset (𝓞 K)) (I : Ideal (𝓞 K))
    (v : Ω → 𝓞 K) (hv : Function.Injective v) (ht : ∀ i, v i ∈ T)
    (z : Ω → X) (hz : ∀ i j, z i = z j → v i - v j ∈ I)
    (t : X) :
    ∃ a : 𝓞 K, (Finset.univ.filter (fun i => z i = t)).card ≤
      ((T.image (fun n => a+n)).filter (fun n => n ∈ I)).card := by
  by_cases h : ∃ j, z j = t
  · obtain ⟨j,hj⟩ := h
    refine ⟨-v j,Finset.card_le_card_of_injOn (fun i => -v j + v i) ?_ ?_⟩
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v i,ht i,rfl⟩,?_⟩
      change -v j + v i ∈ I
      rw [add_comm,← sub_eq_add_neg]
      exact hz i j ((Finset.mem_filter.mp hi).2.trans hj.symm)
    · intro i _ k _ he
      exact hv (add_left_cancel he)
  · have hn : ∀ i, z i ≠ t := fun i hi => h ⟨i,hi⟩
    exact ⟨0,by simp [hn]⟩

variable {P Q : Finset (𝓞 K)}
    [∀ p, Fintype (𝓞 K ⧸ principalRow P p)]
    [∀ q, Fintype (𝓞 K ⧸ principalRow Q q)]

theorem joint_fibre_bound
    (hP : ∀ p ∈ P, Prime (Ideal.span {p})) (hQ : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑Q)
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    {h : 𝓞 K} (hh : ∀ p, h ∉ principalRow P p) (hk : ∀ q, h ∉ principalRow Q q)
    (T : Finset (𝓞 K)) (v : Ω → 𝓞 K) (hv : Function.Injective v) (ht : ∀ i, v i ∈ T)
    (x : 𝓞 K) (w : Ω → ℝ) {W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ W)
    (hbox : ∀ a, (Ideal.absNorm (bandPeriod P Q) : ℝ) *
      ((T.image (fun n => a+n)).filter (fun n => n ∈ bandPeriod P Q)).card ≤ B) :
    BlockSample w (fun i => (bandStart P (x + h*v i),bandStart Q (x + h*v i))) (W*B) := by
  let z (i : Ω) := (bandStart P (x + h*v i),bandStart Q (x + h*v i))
  apply weighted_fibres w z hW hB hw hw'
  intro t
  obtain ⟨y,hy⟩ := translated_fibre T (bandPeriod P Q) v hv ht z
    (fun _ _ he => pair_fibre hP hQ hh hk he) t
  rw [period_card hP hQ hi hj hd]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) (by positivity)).trans (hbox y)

theorem aligned_sample (e : Coordinates K) (N : ℕ)
    (hP : ∀ p ∈ P, Prime (Ideal.span {p})) (hQ : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑Q)
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    {h : 𝓞 K} (hh : ∀ p, h ∉ principalRow P p) (hk : ∀ q, h ∉ principalRow Q q)
    (v : Ω → 𝓞 K) (hv : Function.Injective v) (ht : ∀ i, v i ∈ cube e N)
    (x : 𝓞 K) (w : Ω → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ W)
    (hN : Ideal.absNorm (bandPeriod P Q) ≤ N) :
    BlockSample w (fun i => (bandStart P (x + h*v i),bandStart Q (x + h*v i)))
      (W*(2*(N : ℝ))^dK) := by
  refine joint_fibre_bound hP hQ hi hj hd hh hk (cube e N) v hv ht x w hW
    (by positivity) hw hw' ?_
  intro a
  have hpos : 0 < Ideal.absNorm (bandPeriod P Q) := by
    rw [← period_card hP hQ hi hj hd]
    exact Fintype.card_pos
  have hne : bandPeriod P Q ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp hpos.ne'
  have hb := (box_residue_count e _ hne a N).2
  have hh' := (Nat.cast_le (α := ℝ)).mpr hb
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add] at hh'
  exact hh'.trans (pow_le_pow_left₀ (by positivity)
    (by linarith only [(Nat.cast_le (α := ℝ)).mpr hN]) _)

end SarnakK.PrimeTransfer
