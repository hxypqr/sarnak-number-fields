module

public import SarnakK.KaiKBoxMean
public import SarnakK.KaiKBoxPeriod

/-!
# Large unweighted cube means from every rich graph edge
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

private theorem cube_annulus (e : Coordinates K) {B X L : ℝ} {N H : ℕ}
    (hg : SlideGeometry e B N) (hL : 0 < L) (hsmall : B*H ≤ X/(2*L))
    {z n : G} (hz : z ∈ annulus K L X) (hn : n-z ∈ cube e H) :
    n ∈ annulus K (2*L) X := by
  refine mem_annulus.mpr fun φ => ?_
  have hdiff : ‖φ (n:K) - φ (z:K)‖ ≤ B*H := by
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub] using hg.cap H _ hn φ
  obtain ⟨ha,hb⟩ := mem_annulus.mp hz φ
  have hx : X/L = 2*(X/(2*L)) := by field_simp
  have hpos : 0 ≤ X/(2*L) := (mul_nonneg hg.pos.le (Nat.cast_nonneg _)).trans hsmall
  have h₁ := (norm_sub_norm_le _ _).trans hdiff
  rw [norm_sub_rev] at hdiff
  have h₂ := (norm_sub_norm_le _ _).trans hdiff
  constructor <;> linarith

set_option maxHeartbeats 1400000 in
/-- For each retained edge there is a cube of a prescribed side, with step
at most D², lying inside both pulled-back cutoffs. Its unweighted mean
retains a fixed inverse power of the graph threshold parameter. -/
theorem Rich.cube_mean (e : Coordinates K) :
    ∀ᶠ D : ℕ in atTop, ∀ {A : BallSupply K} {k H Q N l : ℕ}
      {L X β c B C : ℝ} {ι : Type} {x : ι → G} {I : ι → Set G}
      {ψ f : ι → G → ℂ} {Z : Finset G} {idx : ↥Z → ι}
      {E : Finset ((↥Z × ↥(A.T Q)) × (↥Z × ↥(A.T Q)))},
      k ≤ D → CutWindows e x I L X H β c k → WindowPeriod ψ D → (∀ i n, ‖f i n‖ ≤ 1) →
      0 < L → 0 ≤ β → 0 < Q → Q ≤ H → SlideGeometry e B N →
      B*((enlargement β*H:ℕ):ℝ) ≤ X/(2*(2*L)) →
      (∀ z, z.val = x (idx z) + centredOffset e (β*H)) →
      Rich Z (A.T Q) E (fun z => piece I ψ f (idx z))
        (enlargement β*H) Q N (2*L) X B C ((2*D:ℝ)^5)⁻¹ →
      0 < l → (l:ℝ)*D^10 ≤ ((enlargement β*H:ℕ):ℝ)/Q →
      ∀ a ∈ E,
      let i := idx a.1.1
      let j := idx a.2.1
      let p := a.1.2.val
      let q := a.2.2.val
      ∃ (m : G) (d : ℕ), 0 < d ∧ d ≤ D^2 ∧ p*m ∈ I i ∧ q*m ∈ I j ∧
        (∀ t ∈ cube e l, p*(m+d*t) ∈ I i ∧ q*(m+d*t) ∈ I j) ∧
        ((D^10:ℕ):ℝ)⁻¹ < ‖𝔼 t : ↥(cube e l),
          f i (p*(m+d*t.val)) * conj (f j (q*(m+d*t.val)))‖ := by
  filter_upwards [cube_mean_of_preimage e] with D h
  intro A k H Q N l L X β c B C ι x I ψ f Z idx E hk W hψ hf hL hβ hQ hH hg hx hz R hl hl' a ha
  let i := idx a.1.1
  let j := idx a.2.1
  let p := a.1.2.val
  let q := a.2.2.val
  let v := enlargement β*H
  let T := annulus K (4*(2*L)) (X/Q)
  let S := T.filter (fun n => p*n ∈ I i ∧ q*n ∈ I j)
  let u := fun n => crossTest ψ i j p q n * crossTest f i j p q n
  have hp : p ∈ A.T Q := a.1.2.property
  have hv : Q ≤ v := hH.trans (Nat.le_mul_of_pos_left _ (enlargement_pos _))
  have hsite (n) (hn : n ∈ I i) : n-a.1.1.val ∈ cube e v := by
    rw [hz]
    exact offset_cube e hβ (hQ.trans_le hH) (W.sites _ _ hn)
  have hs (n) : n ∈ S ↔ p*n ∈ I i ∧ q*n ∈ I j := by
    refine ⟨fun hn => (Finset.mem_filter.mp hn).2, fun hn => Finset.mem_filter.mpr ⟨?_,hn⟩⟩
    exact dyadic_mem_annulus_of_mul hQ (by positivity : 0 < 2*L) (A.scaled _ _ hp)
      (cube_annulus e hg (by positivity) hx (R.centre a.1.1.property) (hsite _ hn.1))
  have hb := crossTest_bound (fun i => (hψ i).1) i j p q
  have hu (n) (_ : n ∈ S) : ‖u n‖ ≤ 1 := by
    unfold u
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb n)).trans (crossTest_bound hf i j p q n)
  have hsum := R.overlap a ha
  rw [plain_eq_crossTest] at hsum
  obtain ⟨d,hd,hd',hperiod⟩ := crossTest_period hψ i j p q
  obtain ⟨m,hm,hinside,hmean⟩ := h (A := A) hk (W.region i) (W.region j) hsite
    hQ hv hp hs hd hd' hl hl' hu hsum
  obtain ⟨hi,hj⟩ := (hs _).mp hm
  refine ⟨m,d,hd,hd',hi,hj,fun t ht => (hs _).mp (hinside t ht),?_⟩
  simp only [u,hperiod,← Finset.mul_expect, norm_mul] at hmean
  exact hmean.trans_le (mul_le_of_le_one_left (norm_nonneg _) (hb m))

end SarnakK.PrimeTransfer.MarkGraph
