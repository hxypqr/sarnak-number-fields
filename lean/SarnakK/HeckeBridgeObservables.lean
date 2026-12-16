module

public import SarnakK.HeckeBridgeChart

/-!
# Freezing the observable in an inverse theorem

No choice of compact representative is required to be continuous.
Nets at fixed accuracy give a finite list of actual observables,
uniformly on the entire group in coordinates. Their cardinality need
not be polynomial in the requested accuracy.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Malcev
open Metric
open scoped Classical

private theorem finite_unit_net (E : Type) [NormedAddCommGroup E] [ProperSpace E]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset E, (∀ x ∈ t, ‖x‖ ≤ 1) ∧
    ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ t, ‖x-y‖ ≤ ε := by
  obtain ⟨s,hs,hfin,h⟩ := (isCompact_closedBall (0:E) 1).finite_cover_balls hε
  refine ⟨hfin.toFinset,?_,?_⟩
  · intro x hx
    simpa only [mem_closedBall,dist_zero_right] using hs (hfin.mem_toFinset.mp hx)
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (h (a := x)
    (by simpa only [mem_closedBall,dist_zero_right] using hx))
  refine ⟨y,hfin.mem_toFinset.mpr hy,?_⟩
  simpa only [dist_eq_norm] using (mem_ball.mp hxy).le

variable {r : ℕ} (A : Chart r) {L ε : ℝ}

theorem Chart.finite_observables (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ T : Finset (Space r → ℂ), (∀ F ∈ T, A.Observable L F) ∧
      ∀ F, A.Observable L F → ∃ G ∈ T, ∀ x, ‖F x - G x‖ ≤ ε := by
  obtain ⟨C,hC,d,hmod⟩ := A.observable_modulus hL
  let ρ := ε / (4*(C+1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : C*ρ ≤ ε/4 := by
    calc
      _ ≤ (C+1)*ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      _ = ε/4 := by unfold ρ; field_simp
  obtain ⟨t,ht,hcov⟩ := finite_unit_net (Space r) hρ
  obtain ⟨z,_,hz⟩ := finite_unit_net ℂ (by positivity : 0 < ε/4)
  let O := {F : Space r → ℂ // A.Observable L F}
  have pick (F : O) (i : ↥t) : ∃ c : ↥z, ‖F.val i.val - c.val‖ ≤ ε/4 := by
    obtain ⟨c,hc,hd⟩ := hz _ (F.property.unit i.val)
    exact ⟨⟨c,hc⟩,hd⟩
  choose name hn using pick
  let rep (i : Set.range name) : O := Classical.choose i.property
  let T := Finset.univ.image (fun i : Set.range name => (rep i).val)
  refine ⟨T,?_,?_⟩
  · intro F hF
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hF
    exact (rep i).property
  intro F hF
  let b : O := ⟨F,hF⟩
  let j := Set.rangeFactorization name b
  let G := rep j
  have he : name G = name b := Classical.choose_spec j.property
  refine ⟨G.val,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := A.reduce x
  rw [← hxy hF,← hxy G.property]
  obtain ⟨w,hw,hw'⟩ := hcov _ hy
  let i : ↥t := ⟨w,hw⟩
  have approx (D : O) : ‖D.val y - (name D i).val‖ ≤ ε/4 + ε/4 := by
    have h := hmod D.property le_rfl y w hy (ht _ hw)
    rw [one_pow,mul_one] at h
    exact (norm_sub_le_norm_sub_add_norm_sub _ (D.val w) _).trans
      (add_le_add ((h.trans (mul_le_mul_of_nonneg_left hw' hC)).trans hρ') (hn D i))
  have hg := approx G
  rw [he,norm_sub_rev] at hg
  exact (norm_sub_le_norm_sub_add_norm_sub _ (name b i).val _).trans
    ((add_le_add (approx b) hg).trans (by linarith))

end SarnakK.Malcev
