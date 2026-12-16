module

public import SarnakK.MarkWaveLawBounds

/-!
# Coordinate laws for factors and central quotients
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting
open MvPolynomial NumberField Malcev
open scoped Classical BigOperators

variable {I J : Type} {G H : Type} [Group G] [Group H] {s D : ℕ}
    {X : G → I → ℝ} {Y : H → J → ℝ}

def Formula (s D : ℕ) (X : G → I → ℝ) (i : I) : Prop :=
  (∃ p, PolySize s D p ∧ ∀ x, X (x⁻¹) i = p.eval₂ (algebraMap ℚ ℝ) (X x)) ∧
  (∃ p, PolySize s D p ∧ ∀ x y, X (x*y) i = p.eval₂ (algebraMap ℚ ℝ) (Sum.elim (X x) (X y)))

structure CoordinateLaws (s D : ℕ) (X : G → I → ℝ) : Prop where
  zero : X 1 = 0
  formula : ∀ i, Formula s D X i

namespace CoordinateLaws

theorem realized {p : Presentation} {M : Realization p} (h : NilSize M s D) :
    CoordinateLaws s D M.law.coord :=
  ⟨h.identity,fun i => ⟨⟨_,h.inv i,fun x => M.law.invLaw x i⟩,
    ⟨_,h.mul i,fun x y => M.law.mulLaw x y i⟩⟩⟩

theorem laws (h : CoordinateLaws s D X) : Laws D.factorial s X := by
  refine ⟨Nat.factorial_pos _,fun i => congrFun h.zero _,fun i => ?_,fun i => ?_⟩
  · obtain ⟨p,hp,he⟩ := (h.formula i).1
    exact ⟨_,⟨p,hp.common,fun _ => rfl⟩,he⟩
  obtain ⟨p,hp,he⟩ := (h.formula i).2
  exact ⟨_,⟨p,hp.common,fun _ => rfl⟩,he⟩

theorem factor (h : CoordinateLaws s D X) (hD : 0 < D)
    (π : H →* G) {f : I → J} (hf : Function.Injective f)
    (he : ∀ x i, Y x (f i) = X (π x) i) (i : I) : Formula s D Y (f i) := by
  obtain ⟨⟨p,hp,ha⟩,⟨q,hq,hb⟩⟩ := h.formula i
  refine ⟨⟨_,hp.inject hf hD,?_⟩,⟨_,hq.inject (hf.sumMap hf) hD,?_⟩⟩
  · intro x
    rw [he,map_inv,ha,eval₂_rename,show Y x ∘ f = X (π x) from funext (he x)]
  intro x y
  rw [he,map_mul,hb,eval₂_rename]
  have hh : Sum.elim (Y x) (Y y) ∘ Sum.map f f = Sum.elim (X (π x)) (X (π y)) := by
    funext j; cases j <;> exact he _ _
  rw [hh]

theorem project (h : CoordinateLaws s D Y) (π : H →* G) {f : I → J}
    (hf : Function.Injective f) (he : ∀ x i, Y x (f i) = X (π x) i)
    (lift : ∀ x, ∃ a, π a = x ∧ ∀ j, j ∉ Set.range f → Y a j = 0) :
    CoordinateLaws s D X := by
  refine ⟨?_,fun i => ?_⟩
  · funext i
    rw [← map_one π,← he,h.zero]
    rfl
  obtain ⟨⟨p,hp,ha⟩,⟨q,hq,hb⟩⟩ := h.formula (f i)
  refine ⟨⟨_,hp.project hf,?_⟩,⟨_,hq.project (hf.sumMap hf),?_⟩⟩
  · intro x
    obtain ⟨a,rfl,ha'⟩ := lift x
    rw [← map_inv,← he,ha,eval_project hf p (he a) ha']
  intro x y
  obtain ⟨a,rfl,ha'⟩ := lift x
  obtain ⟨b,rfl,hb'⟩ := lift y
  rw [← map_mul,← he,hb]
  symm
  refine eval_project _ _ ?_ ?_
  · rintro (j|j)
    · exact he a j
    exact he b j
  rintro (j|j) hj
  · exact ha' j (by rintro ⟨l,rfl⟩; exact hj ⟨.inl l,rfl⟩)
  exact hb' j (by rintro ⟨l,rfl⟩; exact hj ⟨.inr l,rfl⟩)

end CoordinateLaws
end SarnakK.PrimeTransfer.MarkWave.Lifting
