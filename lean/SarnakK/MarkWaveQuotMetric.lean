module

public import SarnakK.HeckeBridgeCentralMetric

/-!
# A right invariant pseudometric on a quotient group

The distance is the infimum over representatives in both fibres.
Translating a pair on the right matches the middle representatives
for the triangle inequality. Compact section bounds descend with
no loss in the Lipschitz constant.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.CentralMap
open NumberField
open scoped Classical BigOperators

variable {G H : Type} [Group G] [Group H] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]
    {Γ : Subgroup G} {Λ : Subgroup H}

variable (c : CentralMap Γ Λ)

def distances (x y : H) : Set ℝ :=
  {t | ∃ a b : G, c.π a = x ∧ c.π b = y ∧ dist a b = t}

def δ (x y : H) := sInf (c.distances x y)

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem lower {x y : H} {A : ℝ}
    (h : ∀ a b : G, c.π a = x → c.π b = y → A ≤ dist a b) : A ≤ c.δ x y := by
  obtain ⟨a,rfl⟩ := c.onto x
  obtain ⟨b,rfl⟩ := c.onto y
  refine le_csInf ⟨_,a,b,rfl,rfl,rfl⟩ ?_
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact h u v hu hv

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem upper (a b : G) : c.δ (c.π a) (c.π b) ≤ dist a b := by
  refine csInf_le ⟨0,?_⟩ ⟨a,b,rfl,rfl,rfl⟩
  rintro _ ⟨u,v,_,_,rfl⟩
  exact dist_nonneg

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem delta_self (x : H) : c.δ x x = 0 := by
  obtain ⟨a,rfl⟩ := c.onto x
  exact le_antisymm ((c.upper a a).trans_eq (dist_self a)) (c.lower fun _ _ _ _ => dist_nonneg)

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem swap (x y : H) : c.δ x y ≤ c.δ y x := by
  apply c.lower
  rintro a b rfl rfl
  exact (c.upper b a).trans_eq (dist_comm _ _)

theorem triangle (x y z : H) : c.δ x z ≤ c.δ x y + c.δ y z := by
  rw [← sub_le_iff_le_add]
  apply c.lower
  rintro a b rfl rfl
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  apply c.lower
  rintro d f hd rfl
  have he : c.π (f*(d⁻¹*b)) = c.π f := by rw [map_mul,map_mul,map_inv,hd,inv_mul_cancel,mul_one]
  rw [sub_le_iff_le_add,add_comm,← he]
  refine (c.upper _ _).trans ((dist_triangle _ b _).trans (add_le_add le_rfl ?_))
  exact le_of_eq (by simpa only [mul_inv_cancel_left] using dist_mul_right d f (d⁻¹*b))

theorem right_le (x y z : H) : c.δ (x*z) (y*z) ≤ c.δ x y := by
  obtain ⟨t,rfl⟩ := c.onto z
  apply c.lower
  rintro a b rfl rfl
  rw [← map_mul,← map_mul]
  exact (c.upper _ _).trans_eq (dist_mul_right _ _ _)

theorem right (x y z : H) : c.δ (x*z) (y*z) = c.δ x y := by
  refine le_antisymm (c.right_le x y z) ?_
  simpa only [mul_inv_cancel_right] using c.right_le (x*z) (y*z) z⁻¹

@[instance_reducible] def quotMetric : PseudoMetricSpace H where
  dist := c.δ
  dist_self := c.delta_self
  dist_comm x y := le_antisymm (c.swap x y) (c.swap y x)
  dist_triangle := c.triangle

theorem quot_isometric : let _ := c.quotMetric; IsIsometricSMul Hᵐᵒᵖ H := by
  let _ := c.quotMetric
  exact ⟨fun z => Isometry.of_dist_eq fun x y => c.right x y z.unop⟩

theorem metric_lift : let _ := c.quotMetric; c.MetricLift 1 := by
  intro _ x y A h
  rw [Nat.cast_one,one_mul]
  exact c.lower h

def sectionBound {r L : ℕ} (s : SectionBound Γ r L) :
    let _ := c.quotMetric
    SectionBound Λ r L := by
  let _ := c.quotMetric
  let f := fun x => (c.proj_onto x).choose
  refine ⟨fun x => c.π (s.rep (f x)),?_,s.label ∘ f,fun _ => s.norm _,?_⟩
  · intro x
    rw [← c.proj_mk,s.lift]
    exact (c.proj_onto x).choose_spec
  exact fun x y => (c.upper _ _).trans (s.dist_le (f x) (f y))

end SarnakK.PrimeTransfer.MarkWave.Lifting.CentralMap
