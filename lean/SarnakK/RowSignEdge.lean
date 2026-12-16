module

public import SarnakK.RowSignDirections
public import SarnakK.RowSignCube
public import SarnakK.Embedding

/-!
# Zero extension with restricted lattice increments
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

variable {A G : Type} [AddCommGroup A] [AddCommGroup G]
variable {B : Finset A} {ρ : A →+ G}

theorem PreservesDiff.edge (hB : PreservesDiff B ρ) (h : A) :
    PreservesDiff (cubeEdge B h) ρ :=
  fun x hx y hy z hz w hw => hB x ((mem_cubeEdge _ _ _).mp hx).1
    y ((mem_cubeEdge _ _ _).mp hy).1 z ((mem_cubeEdge _ _ _).mp hz).1
    w ((mem_cubeEdge _ _ _).mp hw).1

theorem offset_preserves (hB : PreservesDiff B ρ) {u v : A}
    (hu : (cubeEdge B u).Nonempty) (hv : (cubeEdge B v).Nonempty) (he : ρ u = ρ v) :
    u = v := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  obtain ⟨hx,hxu⟩ := (mem_cubeEdge _ _ _).mp hx
  obtain ⟨hy,hyv⟩ := (mem_cubeEdge _ _ _).mp hy
  simpa only [add_sub_cancel_left] using
    hB _ hxu _ hx _ hyv _ hy (by simpa only [add_sub_cancel_left] using he)

theorem extendZero_edge (hB : PreservesDiff B ρ) {h : A}
    (hh : (cubeEdge B h).Nonempty) (f : A → ℂ) :
    multiplicativeDiff (extendZero B ρ f) (ρ h) =
      extendZero (cubeEdge B h) ρ (multiplicativeDiff f h) := by
  funext y
  by_cases hu : ∃ x ∈ cubeEdge B h, ρ x = y
  · obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨h₁,h₂⟩ := (mem_cubeEdge _ _ _).mp hx
    rw [extendZero_apply (hB.edge h) _ hx,multiplicativeDiff,← map_add,
      extendZero_apply hB _ h₂,extendZero_apply hB _ h₁]
    rfl
  have hz : extendZero (cubeEdge B h) ρ (multiplicativeDiff f h) y = 0 := by
    rw [extendZero,dite_eq_right hu]
  rw [hz,multiplicativeDiff]
  by_contra hn
  obtain ⟨x,hx,hxy⟩ := extendZero_support (show extendZero B ρ f y ≠ 0 from
    fun he => hn (by rw [he,map_zero,mul_zero]))
  obtain ⟨z,hz,hzy⟩ := extendZero_support (show extendZero B ρ f (y + ρ h) ≠ 0 from
    fun he => hn (by rw [he,zero_mul]))
  have he : z-x = h := offset_preserves hB
    ⟨x,(mem_cubeEdge _ _ _).mpr ⟨hx,by rwa [add_sub_cancel]⟩⟩ hh
    (by rw [map_sub,hzy,hxy,add_sub_cancel_left])
  exact hu ⟨x,(mem_cubeEdge _ _ _).mpr ⟨hx,by rwa [← he,add_sub_cancel]⟩,hxy⟩

variable [Fintype G]

theorem subgroupCube_zero (L : List (AddSubgroup G)) : subgroupCube L (fun _ => 0) = 0 := by
  induction L with
  | nil => simp [subgroupCube]
  | cons H L ih =>
    have h (x : G) : multiplicativeDiff (fun _ => 0) x = fun _ => 0 := by
      funext y
      simp [multiplicativeDiff]
    simp only [subgroupCube,h,ih,Fintype.expect_const]

theorem edge_sum_mod (hB : PreservesDiff B ρ) (H : AddSubgroup G)
    (L : List (AddSubgroup G)) (f : A → ℂ) :
    (∑ u ∈ cubeOffsets B (H.comap ρ), subgroupCube L
      (multiplicativeDiff (extendZero B ρ f) (ρ u))) =
    ∑ v : ↥H, subgroupCube L (multiplicativeDiff (extendZero B ρ f) v.val) := by
  refine Finset.sum_bij_ne_zero (fun u hu _ =>
    ⟨ρ u,AddSubgroup.mem_comap.mp ((mem_cubeOffsets _ _ _).mp hu).2⟩)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
  · intro u hu _ v hv _ he
    exact offset_preserves hB ((mem_cubeOffsets _ _ _).mp hu).1
      ((mem_cubeOffsets _ _ _).mp hv).1 (congrArg Subtype.val he)
  · intro v _ hv
    have he : ∃ y, multiplicativeDiff (extendZero B ρ f) v.val y ≠ 0 := by
      by_contra! hn
      exact hv (by rw [funext hn,subgroupCube_zero])
    obtain ⟨y,hy⟩ := he
    rw [multiplicativeDiff] at hy
    obtain ⟨x,hx,hxy⟩ := extendZero_support (show extendZero B ρ f y ≠ 0 from
      fun he => hy (by rw [he,map_zero,mul_zero]))
    obtain ⟨z,hz,hzy⟩ := extendZero_support (show extendZero B ρ f (y + v.val) ≠ 0 from
      fun he => hy (by rw [he,zero_mul]))
    have hv' : ρ (z-x) = v.val := by rw [map_sub,hzy,hxy,add_sub_cancel_left]
    refine ⟨z-x,(mem_cubeOffsets _ _ _).mpr ⟨⟨x,(mem_cubeEdge _ _ _).mpr
      ⟨hx,by rwa [add_sub_cancel]⟩⟩,AddSubgroup.mem_comap.mpr (hv'.symm ▸ v.property)⟩,
      ?_,Subtype.ext hv'⟩
    rwa [hv']

/-- Exact transfer for any ordered sequence of directional subgroups. -/
theorem restrictedCubeSum_comap (hB : PreservesDiff B ρ)
    (L : List (AddSubgroup G)) (f : A → ℂ) :
    restrictedCubeSum B (L.map (AddSubgroup.comap ρ)) f =
      (Fintype.card G : ℝ) * (L.map (fun H : AddSubgroup G => (Fintype.card ↥H : ℝ))).prod *
      subgroupCube L (extendZero B ρ f) := by
  induction L generalizing B f with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one,restrictedCubeSum_nil,subgroupCube]
    rw [Complex.re_expect,Fintype.expect_eq_sum_div_card,← Complex.re_sum,extendZero_sum hB]
    rw [mul_div_cancel₀ _ (by positivity)]
  | cons H L ih =>
    simp only [List.map_cons,restrictedCubeSum_cons,List.prod_cons,subgroupCube,
      Fintype.expect_eq_sum_div_card]
    have he (u : A) (hu : u ∈ cubeOffsets B (H.comap ρ)) :=
      (ih (hB.edge u) (multiplicativeDiff f u)).trans
        (congrArg (fun w => (Fintype.card G : ℝ) *
          (L.map (fun H : AddSubgroup G => (Fintype.card ↥H : ℝ))).prod * subgroupCube L w)
          (extendZero_edge hB ((mem_cubeOffsets _ _ _).mp hu).1 f).symm)
    rw [Finset.sum_congr rfl he,← Finset.mul_sum,edge_sum_mod hB]
    have hc : (Fintype.card ↥H : ℝ) ≠ 0 := by positivity
    field_simp

theorem restrictedCubeSum_replicate (hB : PreservesDiff B ρ)
    (H : AddSubgroup G) (s : ℕ) (f : A → ℂ) :
    restrictedCubeSum B (List.replicate s (H.comap ρ)) f =
      (Fintype.card G : ℝ) * (Fintype.card ↥H : ℝ)^s *
      subgroupCube (List.replicate s H) (extendZero B ρ f) := by
  simpa only [List.map_replicate,List.prod_replicate] using
    restrictedCubeSum_comap hB (List.replicate s H) f

end SarnakK
