module

public import SarnakK.MarkWaveRetractRank
public import SarnakK.MarkWaveFlag

/-!
# Strict decrease of the kernel dimension in a central factorization

Dual polynomial coordinates make the inclusion of the kernel a split
immersion. Missing the distinguished centre forces the dimension to drop.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev MvPolynomial
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B H : Type} [Group G] [Group B] [Group H] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s a r : ℕ} (U : Flag e S (d+1) k s)

theorem rank_of_line_free (ι : H →* G) (Y : H ≃ (Fin a ⊕ Fin r → ℝ))
    (hzero : Y 1 = 0)
    (hbase : ∀ x y, (∀ i, Y x (.inl i) = Y y (.inl i)) → S.φ (ι x) = S.φ (ι y))
    (hf : ∀ i, ∃ p : MvPolynomial (Fin a ⊕ Fin r) ℚ,
      ∀ x, U.space.coord (ι x) i = p.eval₂ (algebraMap ℚ ℝ) (Y x))
    (ht : ∀ j, ∃ p : MvPolynomial U.space.I ℚ,
      ∀ x, Y x j = p.eval₂ (algebraMap ℚ ℝ) (U.space.coord (ι x)))
    (hz : ∀ t, U.line.z t ∈ ι.range → t = 0) : r < d+1 := by
  let w (x : Fin r → ℝ) := Y.symm (Sum.elim 0 x)
  have hw (x) : (U.coord (ι (w x))).1 = (U.coord 1).1 := by
    rw [← map_one ι,← U.projection]
    apply hbase
    intro i
    simp only [w,Y.apply_symm_apply,hzero,Sum.elim_inl,Pi.zero_apply]
  let F (x : Fin r → ℝ) := (U.coord (ι (w x))).2
  choose p hp using ht
  let Z (v : Fin (d+1) → ℝ) : U.space.I → ℝ := Sum.elim (U.coord 1).1 v
  let T (v : Fin (d+1) → ℝ) (j : Fin r) := (p (.inr j)).eval₂ (algebraMap ℚ ℝ) (Z v)
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_pi.mpr
    intro i
    obtain ⟨q,hq⟩ := hf (.inr i)
    have he : (fun x => F x i) =
        (fun x => q.eval₂ (algebraMap ℚ ℝ) (Sum.elim (0 : Fin a → ℝ) x)) := by
      funext x
      change U.space.coord (ι (w x)) (.inr i) = _
      rw [hq]
      simp only [w,Y.apply_symm_apply]
    rw [he]
    apply contDiff_poly_eval
    rintro (j | j)
    · exact contDiff_const
    exact contDiff_apply ℝ (fun _ => ℝ) j
  have hT : ContDiff ℝ 1 T := by
    apply contDiff_pi.mpr
    intro j
    apply contDiff_poly_eval
    rintro (i | i)
    · exact contDiff_const
    exact contDiff_apply ℝ (fun _ => ℝ) i
  have he : T ∘ F = id := by
    funext x j
    have hZ : Z (F x) = U.space.coord (ι (w x)) := by
      funext i
      rcases i with i | i
      · exact congrFun (hw x).symm i
      rfl
    change (p (.inr j)).eval₂ _ (Z (F x)) = x j
    rw [hZ,← hp]
    simp only [w,Y.apply_symm_apply,Sum.elim_inr]
  have h₀ : F 0 = 0 := by
    have ha : w 0 = 1 := by
      apply Y.injective
      rw [hzero]
      unfold w
      rw [Y.apply_symm_apply]
      funext i
      cases i <;> rfl
    unfold F
    rw [ha,map_one,U.zero]
  have hline (t : ℝ) (h : Pi.single (Fin.last d) t ∈ Set.range F) : t = 0 := by
    obtain ⟨x,hx⟩ := h
    apply hz
    refine ⟨w x,U.coord.injective ?_⟩
    change U.coord (ι (w x)) = U.coord (U.z (Fin.last d) t)
    rw [U.entry]
    exact Prod.ext (hw x) hx
  simpa only [Fintype.card_fin] using retract_rank hF hT he h₀ (Fin.last d) hline

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
