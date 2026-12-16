module

public import SarnakK.RaisingBridgeShapeGrid

/-!
# Adjacent levels of the shaped grid

An upward edge multiplies by the common profile and a downward
edge cancels it. Both enlarge the width by the same small factor.
The estimates are uniform in the prime radius and mesh.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


def onMesh (e : Coordinates K) (J : Finset (𝓞 K)) (h : ℕ) (x : 𝓞 K) : Prop :=
  ∃ y : ↥J, ∃ v : ↥(cube e h), (h : 𝓞 K)*y.val+v.val = x

structure ShapeEdges (e : Coordinates K) (a R W Y : ℝ) : Prop where
  inside : ∀ {h : ℕ} {r : InfinitePlace K → ℝ} {x : 𝓞 K},
    0 < h → ProfileBound r R → onMesh e (shapeSet r R W Y) h x →
    WithinProfile r (a*W) (h*Y) x
  push : ∀ {n h : ℕ} {r s : InfinitePlace K → ℝ} {p x : 𝓞 K},
    0 < n → 0 < h → ProfileBound s R → ProfileBound (r*s) R →
    WithinProfile r a n p → onMesh e (shapeSet s R W Y) h x →
    onMesh e (shapeSet (r*s) R (a^3*W) Y) (n*h) (p*x)
  pull : ∀ {n h : ℕ} {r s : InfinitePlace K → ℝ} {p x : 𝓞 K},
    0 < n → 0 < h → ProfileBound r 2 → ProfileBound s R → ProfileBound (r*s) R →
    WithinProfile r a n p → onMesh e (shapeSet (r*s) R W Y) (n*h) (p*x) →
    onMesh e (shapeSet s R (a^3*W) Y) h x

theorem shape_edges (e : Coordinates K) {a R W : ℝ} (ha : 1 < a)
    (hR : 0 < R) (hW : 1 < W) :
    ∀ᶠ Y : ℝ in atTop, ShapeEdges e a R W Y := by
  have ha' := zero_lt_one.trans ha
  have hw := zero_lt_one.trans hW
  have he : a^3*W/a = a*(a*W) := by field_simp
  filter_upwards [shape_grid e ha hR hW.le,shape_grid e ha hR (width_step hW ha).le]
    with Y h₁ h₂
  refine ⟨?_,?_,?_⟩
  · rintro h r x hh hr ⟨j,v,rfl⟩
    exact (h₁ hr h hh).1 j v
  · rintro n h r s p x hn hh hs hprod hp ⟨j,v,rfl⟩
    refine (h₂ hprod (n*h) (Nat.mul_pos hn hh)).2 _ ?_
    rw [he,Nat.cast_mul,mul_assoc]
    exact hp.mul ((h₁ hs h hh).1 j v) (by positivity)
  rintro n h r s p x hn hh hr hs hprod hp ⟨j,v,hv⟩
  have hx := (h₁ hprod (n*h) (Nat.mul_pos hn hh)).1 j v
  rw [hv,Nat.cast_mul,mul_assoc] at hx
  refine (h₂ hs h hh).2 _ ?_
  rw [he]
  exact hp.div hx ha' (hr.pos (by norm_num)) (by positivity)

end SarnakK.PrimeTransfer
