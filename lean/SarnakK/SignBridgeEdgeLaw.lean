module

public import SarnakK.SignBridgeAnchor

/-!
# Differencing commutes with restriction to the observation box
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {A G : Type} [AddCommGroup A] [AddCommGroup G]
variable {B : Finset A} {ρ : A →+ G}

theorem preserves_edge (hB : PreservesDiff B ρ) (h : A) : PreservesDiff (cubeEdge B h) ρ :=
  fun x hx y hy z hz w hw => hB x ((mem_cubeEdge _ _ _).mp hx).1
    y ((mem_cubeEdge _ _ _).mp hy).1 z ((mem_cubeEdge _ _ _).mp hz).1
    w ((mem_cubeEdge _ _ _).mp hw).1

theorem edge_embed (hB : PreservesDiff B ρ) (f : A → ℂ) (h : A)
    (hh : (cubeEdge B h).Nonempty) :
    multiplicativeDiff (extendZero B ρ f) (ρ h) =
      extendZero (cubeEdge B h) ρ (multiplicativeDiff f h) := by
  funext x
  by_cases hx : ∃ u ∈ cubeEdge B h, ρ u = x
  · obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨hv,hw⟩ := (mem_cubeEdge _ _ _).mp hu
    rw [extendZero_apply (preserves_edge hB h) _ hu]
    simp only [multiplicativeDiff,← map_add,extendZero_apply hB f hv,extendZero_apply hB f hw]
  · rw [extendZero,dite_eq_right hx]
    by_contra hn
    have hz := mul_ne_zero_iff.mp (show extendZero B ρ f (x+ρ h) *
      conj (extendZero B ρ f x) ≠ 0 from hn)
    obtain ⟨u,hu,he⟩ := extendZero_support (show extendZero B ρ f x ≠ 0 from
      fun he => hz.2 (by rw [he,map_zero]))
    obtain ⟨v,hv,hv'⟩ := extendZero_support hz.1
    obtain ⟨w,hw⟩ := hh
    obtain ⟨hw,hw'⟩ := (mem_cubeEdge _ _ _).mp hw
    have hd : v-u = w+h-w := hB v hv u hu _ hw' _ hw
      (by rw [map_sub,hv',he,add_sub_cancel_left,add_sub_cancel_left])
    rw [add_sub_cancel_left] at hd
    exact hx ⟨u,(mem_cubeEdge _ _ _).mpr ⟨hu,by rwa [← hd,add_sub_cancel]⟩,he⟩

theorem vdiff_embed (hB : PreservesDiff B ρ) (f : A → ℂ) (h : G) :
    ∃ g : A → ℂ, vdiff (extendZero B ρ f) h = extendZero B ρ g := by
  refine ⟨fun x => vdiff (extendZero B ρ f) h (ρ x),?_⟩
  funext y
  by_cases hy : ∃ x ∈ B, ρ x = y
  · obtain ⟨x,hx,rfl⟩ := hy
    rw [extendZero_apply hB _ hx]
  · simp [vdiff,extendZero,hy]

theorem vdiff_mul_comm (f : G → ℂ) (h k : G) :
    vdiff (multiplicativeDiff f k) h = multiplicativeDiff (vdiff f h) k := by
  funext x
  simp only [vdiff,multiplicativeDiff,map_mul,starRingEnd_self_apply,add_right_comm x h k]
  ring

theorem Law.sum {α β : Type} (θ : Law α) (s : Finset β) (F : β → α → ℝ) :
    ∑ b ∈ s, θ.avg (F b) = θ.avg (fun a => ∑ b ∈ s, F b a) := by
  simp only [Law.avg,Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  rw [Finset.sum_comm]

end SarnakK.DifferenceLaw
