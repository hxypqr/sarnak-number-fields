module

public import SarnakK.AlignedStarts
public import SarnakK.IdealLaw

/-!
# Averaging periodic envelopes over the sampling windows

A nonperiodic choice of test can be dominated by an envelope that
only sees the public residue and the individual prime residues.
The ordinary volume normalization is retained even if the window
has density zero.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology
open scoped BigOperators Classical

variable {R : Type} [CommRing R] {A : ℝ → Finset R} {W : ℝ → ℝ}

theorem periodic_mean_zero (reg : RegularWindows A W) (q : Ideal R)
    [Fintype (R ⧸ q)] (F : (R ⧸ q) → ℝ) (hf : 𝔼 z, F z = 0) :
    Tendsto (fun T => (∑ n ∈ A T, F (Ideal.Quotient.mk q n)) / W T) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := Set.finite_range (fun z => |F z|) |>.bddAbove
  have hbound (T : ℝ) (n : R) : |F (Ideal.Quotient.mk q n)| ≤ |b|+1 :=
    (hb (Set.mem_range_self _)).trans (by linarith only [le_abs_self b])
  have h := aligned_starts reg q 0 Quotient.out (Equiv.refl _) (Ideal.Quotient.mk_out)
    (fun _ n => F (Ideal.Quotient.mk q n)) (by positivity : 0 < |b|+1) hbound
  have he (T : ℝ) :
      (𝔼 i : R ⧸ q, ∑ n ∈ A T,
        if Ideal.Quotient.mk q n = 0 then F (Ideal.Quotient.mk q (n + Quotient.out i))
        else 0) = 0 := by
    rw [Finset.expect_sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hn : Ideal.Quotient.mk q n = 0
    · simp only [hn,ite_true,map_add,Ideal.Quotient.mk_out,zero_add]
      exact hf
    · simp only [ite_eq_right hn,Finset.expect_const_zero]
  have hv := h.neg
  rw [neg_zero] at hv
  refine hv.congr' (Eventually.of_forall fun T => ?_)
  dsimp only
  erw [he T,mul_zero,zero_div,zero_sub,neg_neg]

theorem periodic_mean (reg : RegularWindows A W) (q : Ideal R)
    [Fintype (R ⧸ q)] (F : (R ⧸ q) → ℝ) :
    Tendsto (fun T => ((∑ n ∈ A T, F (Ideal.Quotient.mk q n)) -
      (A T).card * (𝔼 z, F z)) / W T) atTop (𝓝 0) := by
  have h := periodic_mean_zero reg q (fun z => F z - (𝔼 y, F y)) (by
    rw [Finset.expect_sub_distrib,Fintype.expect_const,sub_self])
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] using h

theorem periodic_joint {I : Type} [Fintype I] [DecidableEq I]
    (reg : RegularWindows A W) (q : Ideal R) [Fintype (R ⧸ q)]
    (p : I → Ideal R) [∀ i, Fintype (R ⧸ p i)]
    (hq : ∀ i, IsCoprime q (p i)) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (F : (R ⧸ q) → (∀ i, R ⧸ p i) → ℝ) :
    Tendsto (fun T => ((∑ n ∈ A T, F (Ideal.Quotient.mk q n)
      (fun i => Ideal.Quotient.mk (p i) n)) - (A T).card * (𝔼 b, 𝔼 z, F b z)) / W T)
      atTop (𝓝 0) := by
  let E := IdealLaw.crt q p hq hp
  let _ : Fintype (R ⧸ (q ⊓ ⨅ i, p i)) := Fintype.ofEquiv _ E.symm
  have h := periodic_mean reg (q ⊓ ⨅ i, p i) (fun z => F (E z).1 (E z).2)
  rw [IdealLaw.joint q p hq hp F] at h
  exact h

theorem periodic_envelope {I : Type} [Fintype I] [DecidableEq I]
    (reg : RegularWindows A W) (q : Ideal R) [Fintype (R ⧸ q)]
    (p : I → Ideal R) [∀ i, Fintype (R ⧸ p i)]
    (hq : ∀ i, IsCoprime q (p i)) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (F : (R ⧸ q) → (∀ i, R ⧸ p i) → ℝ) {M ε : ℝ}
    (hm : (𝔼 b, 𝔼 z, F b z) ≤ M) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ f : R → ℝ,
      (∀ n ∈ A T, f n ≤ F (Ideal.Quotient.mk q n) (fun i => Ideal.Quotient.mk (p i) n)) →
      (∑ n ∈ A T, f n) ≤ (A T).card * M + ε * W T := by
  have h := periodic_joint reg q p hq hp F
  filter_upwards [reg.pos,(tendsto_order.mp h).2 _ he] with T ht hT f hf
  have hb := (div_lt_iff₀ ht).mp hT
  exact (Finset.sum_le_sum hf).trans ((sub_le_iff_le_add'.mp hb.le).trans
    (add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) le_rfl))

end SarnakK.OrdinaryLaw
