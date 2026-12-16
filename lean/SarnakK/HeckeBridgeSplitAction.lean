module

public import SarnakK.HeckeBridgeSplitFrame

/-!
# Affine substitutions on a layer preserve the leading component
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
open Interpolation Malcev Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s i h j N W q T C B Y u : ℕ} {ρ : ℝ} {P : Finset (𝓞 K)}
    {A : Type} [AddCommGroup A]

variable {I : Type} {D : ℕ → Type} [Fintype I] [∀ j, Fintype (D j)]

def Fields.subst (e : Coordinates K) (s : ℕ) (I : Type) (b p : 𝓞 K) :
    Fields e s I →ₗ[ℝ] Fields e s I where
  toFun x := ⟨fun t => x.val (b+p*t),fun i =>
    (Fields.polynomial x i).affine (AddMonoidHom.mulLeft p) b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace SplitFrame
variable (L : SplitFrame I D)

def action (e : Coordinates K) (s : ℕ) (b p : 𝓞 K) : Rows e s D →+ Rows e s D :=
  ((L.records e s).comp ((Fields.subst e s I b p).comp (L.realize e s))).toAddMonoidHom

omit [Fintype I] in
theorem supported {x : Rows e s D} (hx : (Rows.jet e s D).Supports j x) (a : I) :
    (Terms.monomials e j).Spans (fun t => (L.realize e s x).val t a) := by
  apply truncate_degree (Fields.polynomial (L.realize e s x) a)
  intro l hl
  rcases le_or_gt l s with h|h
  · have hz : x.val l = 0 := funext fun t => funext fun b => congrFun (hx l hl b) t
    funext t
    change Fields.extract e s l I (L.realize e s x) t a = 0
    rw [L.read_realize _ _ h,hz,Pi.zero_apply,map_zero,Pi.zero_apply]
  exact part_vanish (Fields.polynomial (L.realize e s x) a) le_rfl h

theorem leading {x : Rows e s D} (hx : (Rows.jet e s D).Supports j x)
    (b p t : 𝓞 K) :
    (L.action e s b p x).val j t = x.val j (p*t) := by
  rcases le_or_gt j s with hj|hj
  · let y := L.realize e s x
    have h : Fields.extract e s j I (Fields.subst e s I b p y) t =
        Fields.extract e s j I y (p*t) :=
      funext fun i => part_affine (L.supported hx i) hj b t (AddMonoidHom.mulLeft p)
    change L.read j (Fields.extract e s j I (Fields.subst e s I b p y) t) = _
    rw [h,L.read_realize _ _ hj,L.right]
  rw [Rows.vanish _ _ hj,Rows.vanish x _ hj]
  rfl

end SplitFrame
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
