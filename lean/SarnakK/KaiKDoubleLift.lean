module

public import SarnakK.KaiKDoubleComm

/-! # Lifting a horizontal projection through the lower central series -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan.Nil.Double
open Subgroup
open scoped Classical commutatorElement

variable {G : Type} [Group G] {H J : Subgroup G} {M : Subgroup (G × G)}
    {x y a b : G} {j : ℕ}

/-- A lift with first coordinate congruent to x, and second coordinate zero,
in the j-th lower central quotient. -/
def Lifts (H : Subgroup G) (M : Subgroup (G × G)) (j : ℕ) (x : G) : Prop :=
  ∃ y ∈ H.lowerCentralSeries j, ∃ v ∈ H.lowerCentralSeries (j+1),
    (y,v) ∈ M ∧ y*x⁻¹ ∈ H.lowerCentralSeries (j+1)

def shadow (H : Subgroup G) (M : Subgroup (G × G)) (j : ℕ) : Subgroup G where
  carrier := {x | Lifts H M j x}
  one_mem' := ⟨1,one_mem _,1,one_mem _,M.one_mem,by simp⟩
  mul_mem' := by
    rintro x x' ⟨y,hy,v,hv,hm,he⟩ ⟨y',hy',v',hv',hm',he'⟩
    refine ⟨y*y',(H.lowerCentralSeries j).mul_mem hy hy',v*v',
      (H.lowerCentralSeries _).mul_mem hv hv',M.mul_mem hm hm',?_⟩
    rw [show y*y'*(x*x')⁻¹ = y*(y'*x'⁻¹)*y⁻¹*(y*x⁻¹) by group]
    exact (H.lowerCentralSeries _).mul_mem
      (normal_layer (H.lowerCentralSeries_le_self j hy) he') he
  inv_mem' := by
    rintro x ⟨y,hy,v,hv,hm,he⟩
    refine ⟨y⁻¹,(H.lowerCentralSeries j).inv_mem hy,v⁻¹,
      (H.lowerCentralSeries _).inv_mem hv,M.inv_mem hm,?_⟩
    rw [show y⁻¹*(x⁻¹)⁻¹ = y⁻¹*(y*x⁻¹)⁻¹*(y⁻¹)⁻¹ by group]
    exact normal_layer (H.inv_mem (H.lowerCentralSeries_le_self j hy))
      ((H.lowerCentralSeries _).inv_mem he)

theorem Lifts.bracket (hx : x ∈ H.lowerCentralSeries j) (ha : a ∈ H)
    (h : Lifts H M j x) (h' : Lifts H M 0 a) : Lifts H M (j+1) ⁅x,a⁆ := by
  obtain ⟨y,hy,v,hv,hm,he⟩ := h
  obtain ⟨b,hb,w,hw,hm',he'⟩ := h'
  refine ⟨⁅y,b⁆,bracket_deeper hy hb,⁅v,w⁆,
    bracket_deeper hv (H.lowerCentralSeries_le_self 1 hw),?_,compare_bracket hx ha hb he he'⟩
  have hc : ⁅(y,v),(b,w)⁆ ∈ M := by
    rw [commutatorElement_def]
    exact M.mul_mem (M.mul_mem (M.mul_mem hm hm') (M.inv_mem hm)) (M.inv_mem hm')
  exact hc

theorem lift_lower (hj : J ≤ H) (hl : ∀ x ∈ J, Lifts H M 0 x) (j : ℕ) :
    J.lowerCentralSeries j ≤ shadow H M j := by
  induction j with
  | zero => exact fun x hx => hl x hx
  | succ j ih =>
    rw [lowerCentralSeries_succ]
    exact commutator_le.mpr fun x hx a ha => Lifts.bracket
      (lowerCentralSeries_mono j hj hx) (hj ha) (ih hx) (hl a ha)

theorem lift_at (hj : J ≤ H) (hl : ∀ x ∈ J, Lifts H M 0 x)
    (hx : x ∈ J.lowerCentralSeries j) : Lifts H M j x :=
  lift_lower hj hl j hx

end SarnakK.PrimeClasses.Kai.Vaughan.Nil.Double
