module

public import SarnakK.HeckeBridgeRational

/-!
# One common scalar period and a uniform subgroup for rational translates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
open MvPolynomial

variable {m q d D r : ℕ} {I J : Type}
variable {G H : Type} [Group G] [Group H] {X : G → I → ℝ} {Y : H → J → ℝ}
variable {K : Type} [Field K] [NumberField K]

variable {M C s : ℕ} {Γ : Subgroup G} {Λ : Subgroup H}

/-- Coordinate multiples of M lie inside the given lattice. -/
def Multiple (X : G → I → ℝ) (M : ℕ) (x : G) :=
  ∀ i, ∃ a : ℤ, X x i = M * (a:ℝ)

def Contains (X : G → I → ℝ) (Γ : Subgroup G) (M : ℕ) : Prop :=
  ∀ x, Multiple X M x → x ∈ Γ

theorem Cong.multiple {x : ℝ} (h : Cong (M*q) q x 0) (hq : 0 < q) :
    ∃ a : ℤ, x = M * (a:ℝ) := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h
  have hb : b = 0 := by simpa using h₂.symm
  rw [hb,sub_zero] at h₃
  obtain ⟨k,hk⟩ := h₃
  refine ⟨k,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne' : (q:ℝ) ≠ 0) ?_⟩
  rw [h₁,hk]
  push_cast
  ring

theorem Contains.mem (hΓ : Contains X Γ M) (l : Laws D d X) (hq : 0 < q)
    {x : G} (h : Related X (M*q) q x 1) : x ∈ Γ := by
  refine hΓ x (fun i => ?_)
  have hi := h i
  rw [l.zero] at hi
  exact hi.multiple hq

theorem Multiple.rel {x : G} (h : Multiple X m x) (h₁ : ∀ i, X 1 i = 0) :
    Related X m 1 x 1 := by
  intro i
  obtain ⟨a,ha⟩ := h i
  exact ⟨(m:ℤ)*a,0,by simp [ha],by simp [h₁],by simp⟩

def period (M D d q : ℕ) := M * productCost D d (cost D d q) q

theorem period_pos (hM : 0 < M) (hD : 0 < D) (hq : 0 < q) :
    0 < period M D d q :=
  Nat.mul_pos hM (productCost_pos hD (cost_pos hD hq) hq)

theorem RationalPath.periodic {γ : 𝓞 K → G} (h : RationalPath X q γ)
    (l : Laws D d X) (hΓ : Contains X Γ M) (hq : 0 < q) :
    PeriodicCosets Γ (period M D d q) γ := by
  intro a b hab
  rw [QuotientGroup.eq]
  have hr := l.product (l.inverse (h (m := period M D d q) (a := a) (b := a) rfl)) (h hab.symm)
  rw [inv_mul_cancel] at hr
  exact hΓ.mem l (productCost_pos l.pos (cost_pos l.pos hq) hq) hr

def conjugateCost (D d C s q : ℕ) :=
  productCost D d (productCost D d (cost D d q) (cost C s 1)) q

theorem conjugateCost_pos (hD : 0 < D) (hC : 0 < C) (hq : 0 < q) :
    0 < conjugateCost D d C s q :=
  productCost_pos hD (productCost_pos hD (cost_pos hD hq) (cost_pos hC Nat.one_pos)) hq

def scaledLattice (Y : H → J → ℝ) (m : ℕ) : Subgroup H :=
  Subgroup.closure {x | Multiple Y m x}

theorem scaling_contains (Y : H → J → ℝ) (m : ℕ) :
    Contains Y (scaledLattice Y m) m :=
  fun _ h => Subgroup.subset_closure h

theorem compatible_scaled {ι : H →* G} (l : Laws D d X)
    (hΓ : Contains X Γ M) (hι : MapBound C s Y X ι)
    (hy : ∀ i, Y 1 i = 0) (hc : 0 < C) (hq : 0 < q)
    {x : G} (hx : Related X (M * conjugateCost D d C s q) q x x) :
    Compatible ι (scaledLattice Y (M * conjugateCost D d C s q)) Γ x := by
  let σ : H →* G := (MulAut.conj x⁻¹).toMonoidHom.comp ι
  have he (z : H) : σ z = x⁻¹ * ι z * x := by simp [σ]
  have hs : scaledLattice Y (M * conjugateCost D d C s q) ≤ Γ.comap σ := by
    rw [scaledLattice,Subgroup.closure_le]
    intro z hz
    change σ z ∈ Γ
    rw [he]
    change Multiple Y (M * conjugateCost D d C s q) z at hz
    have h := hι.eval (hz.rel hy)
    rw [map_one] at h
    have hr := l.product (l.product (l.inverse hx) h) hx
    rw [mul_one,inv_mul_cancel] at hr
    exact hΓ.mem l (conjugateCost_pos l.pos hc hq) hr
  exact fun z hz => (he z) ▸ (show σ z ∈ Γ from hs hz)

end Lifting
end SarnakK.PrimeTransfer.MarkWave
