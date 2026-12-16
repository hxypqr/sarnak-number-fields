module

public import SarnakK.MarkWaveScore

/-!
# A finite separating mixture by quadratic regularization

A witness may depend on the proposed approximation. At each round
choose a near minimizer of the current penalized score and add its
witness. The midpoint identity bounds the score for *every* competing
wave. This gives an equal-weight separating mixture of length O(τ⁻²)
without assuming closedness or compactness of the dictionary.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators

variable {V : Type} [Fintype V] {B W : Set (V → ℂ)} {C Z a b : V → ℂ} {τ : ℝ}

def potential (C : V → ℂ) (τ : ℝ) (Z a : V → ℂ) :=
  score (C-a) Z + (2/τ) * energy a

omit [Fintype V] in
theorem midway (ha : WaveCost B 1 a) (hb : WaveCost B 1 b) :
    WaveCost B 1 ((1/2:ℝ) • (a+b)) := by
  have h := (ha.add hb).scale (1/2)
  norm_num at h
  simpa only [smul_add] using h

theorem curvature (C : V → ℂ) (τ : ℝ) (Z a b : V → ℂ) :
    potential C τ Z a + potential C τ Z b =
      2 * potential C τ Z ((1/2:ℝ) • (a+b)) + (1/τ) * energy (a-b) := by
  simp only [potential,score_sub,score_scale,score_add]
  have he := congrArg ((2/τ) * ·) (energy_mid a b)
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

omit [Fintype V] in
theorem minimize {F : (V → ℂ) → ℝ} {L δ : ℝ}
    (h : ∀ a, WaveCost B 1 a → L ≤ F a) (hd : 0 < δ) :
    ∃ a, WaveCost B 1 a ∧ ∀ b, WaveCost B 1 b → F a ≤ F b + δ := by
  let S := {x : ℝ | ∃ a, WaveCost B 1 a ∧ x = F a}
  have hn : S.Nonempty := ⟨F 0,0,.increase zero_le_one .zero,rfl⟩
  have hb : BddBelow S := ⟨L,fun x hx => by
    obtain ⟨a,ha,rfl⟩ := hx
    exact h a ha⟩
  obtain ⟨_,⟨a,ha,rfl⟩,ht⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) hd)
  exact ⟨a,ha,fun b hB => ht.le.trans
    (add_le_add (csInf_le hb (show F b ∈ S from ⟨b,hB,rfl⟩)) le_rfl)⟩

theorem add_witness {L : ℝ} (ht : 0 < τ)
    (hZ : ∀ b, WaveCost B 1 b → L ≤ potential C τ Z b)
    (ha : WaveCost B 1 a) (hmin : ∀ b, WaveCost B 1 b →
      potential C τ Z a ≤ potential C τ Z b + τ/4 * Fintype.card V)
    {w : V → ℂ} (hw : unit w) (hgap : τ * Fintype.card V ≤ score (C-a) w)
    (b : V → ℂ) (hb : WaveCost B 1 b) :
    L + τ/2 * Fintype.card V ≤ potential C τ (Z+w) b := by
  have hm := midway ha hb
  have h₁ := curvature C τ Z a b
  have h₂ := penalty ht (a-b) w
  have h₃ := mul_le_mul_of_nonneg_left (energy_le hw) (by positivity : 0 ≤ τ / 4)
  have h₄ : potential C τ (Z+w) b =
      potential C τ Z b + score (C-a) w + score (a-b) w := by
    unfold potential
    rw [score_comm (C-b) (Z+w),score_add,score_comm Z,score_comm w]
    simp only [score_sub]
    ring
  linarith only [h₁,h₂,h₃,h₄,hgap,hZ _ hm,hmin _ hm]

/-- The detection input consists of one bounded witness for each
proposed approximation. -/
def Separates (B W : Set (V → ℂ)) (C : V → ℂ) (τ : ℝ) : Prop :=
  ∀ a, WaveCost B 1 a → ∃ w ∈ W, unit w ∧ τ * Fintype.card V ≤ score (C-a) w

theorem Separates.rounds [Nonempty V] (h : Separates B W C τ) (ht : 0 < τ) (n : ℕ) :
    ∃ w : Fin n → V → ℂ, (∀ i, w i ∈ W ∧ unit (w i)) ∧
      ∀ b, WaveCost B 1 b → n * (τ/2 * Fintype.card V) ≤
        potential C τ (∑ i, w i) b := by
  induction n with
  | zero =>
    refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun b _ => ?_⟩
    simp only [Nat.cast_zero,zero_mul,Finset.univ_eq_empty,Finset.sum_empty,potential,
      score_comm (C-b),score_zero,zero_add]
    exact mul_nonneg (by positivity) (energy_nonneg _)
  | succ n ih =>
    obtain ⟨w,hw,hZ⟩ := ih
    obtain ⟨a,ha,hmin⟩ := minimize hZ (by positivity : 0 < τ/4 * Fintype.card V)
    obtain ⟨z,hz,hunit,hgap⟩ := h a ha
    refine ⟨Fin.snoc (α := fun _ => V → ℂ) w z,?_,fun b hb => ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa only [Fin.snoc_last] using And.intro hz hunit
      · intro j
        simpa only [Fin.snoc_castSucc] using hw j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.snoc_last,Nat.cast_succ,add_mul,one_mul]
      exact add_witness ht hZ ha hmin hunit hgap b hb

end SarnakK.PrimeTransfer.MarkWave
