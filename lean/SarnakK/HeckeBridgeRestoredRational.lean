module

public import SarnakK.HeckeBridgeRayValues
public import SarnakK.HeckeBridgeLiftCosts

/-!
# Uniform rational trajectory denominators after undoing the cube dilation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

open Malcev Hecke
variable {K : Type} [Field K] [NumberField K] {G I : Type} [Group G]
    {X : G → I → ℝ} {γ R : 𝓞 K → G} {e : Coordinates K}
    {j u M Q : ℕ} {z : G}

/-- Common denominator on the positive lattice in the supplied
coordinates. This imposes no bound on the numerators. -/
def PositiveRational (e : Coordinates K) (X : G → I → ℝ) (Q : ℕ) (γ : 𝓞 K → G) :=
  ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∀ x, Positive e x → ∀ i, Denom q (X (γ x) i)

def RayDegree (X : G → I → ℝ) (d : ℕ) (γ : 𝓞 K → G) :=
  ∀ i, OnRays d (fun t => X (γ t) i)

def restoredCost (D j d M Q u : ℕ) :=
  gridCost (gridCost (productCost D j (gridCost Q.factorial 1 d) M) u.factorial d) 1 d

theorem restoredCost_pos (hD : 0 < D) (hM : 0 < M) :
    0 < restoredCost D j d M Q u :=
  gridCost_pos (gridCost_pos (productCost_pos hD
    (gridCost_pos (Nat.factorial_pos _) Nat.one_pos) hM) (Nat.factorial_pos _)) Nat.one_pos

theorem restoredCost_tower {D j d M Q u : ℕ → ℕ} (hD : TowerBound D) (hj : TowerBound j)
    (hd : TowerBound d) (hM : TowerBound M) (hQ : TowerBound Q) (hu : TowerBound u) :
    TowerBound (fun n => restoredCost (D n) (j n) (d n) (M n) (Q n) (u n)) := by
  have fact {f : ℕ → ℕ} (h : TowerBound f) : TowerBound (fun n => (f n).factorial) :=
    (variable_power h h).mono (fun _ => Nat.factorial_le_pow _)
  have grid {f g : ℕ → ℕ} (h : TowerBound f) (h' : TowerBound g) :
      TowerBound (fun n => gridCost (f n) (g n) (d n)) :=
    h.mul (variable_power (h'.mul (fact hd)) hd)
  exact grid (grid (productCost_tower hD hj (grid (fact hQ) (TowerBound.const 1)) hM)
    (fact hu)) (TowerBound.const 1)

omit [Group G] in
theorem PositiveRational.values (h : PositiveRational e X Q γ) (hg : RayDegree X d γ)
    (t : 𝓞 K) (i : I) : Denom (gridCost Q.factorial 1 d) (X (γ t) i) := by
  obtain ⟨q,hq,hq',hv⟩ := h
  exact positive_values (e := e) (hg i)
    (fun y hy => (hv y hy i).enlarge (Nat.dvd_factorial hq hq')) t

theorem restored_rational (h : PositiveRational e X Q γ) (hg : RayDegree X d γ)
    (laws : Laws D j X) (hz : ∀ i, Denom M (X z i)) (hr : RayDegree X d R)
    {b : 𝓞 K} (hq : 0 < q) (hu : q ≤ u)
    (he : ∀ t, R (b+(q:𝓞 K)*t) = γ t * z) :
    RationalPath X (restoredCost D j d M Q u) R := by
  intro m a c hac i
  refine ray_cong (hr i) (fun t => ?_) hac
  have hq' := Nat.dvd_factorial hq hu
  obtain ⟨k,hk⟩ := hq'
  refine inverse_values (hr i) (Nat.factorial_pos u) b (fun v => ?_) t
  rw [hk,Nat.cast_mul,mul_assoc,he]
  have h₁ : Related X 1 (gridCost Q.factorial 1 d) (γ ((k:𝓞 K)*v)) (γ ((k:𝓞 K)*v)) := by
    intro j
    obtain ⟨x,hx⟩ := h.values hg ((k:𝓞 K)*v) j
    exact Cong.same hx
  have h₂ : Related X 1 M z z := by
    intro j
    obtain ⟨x,hx⟩ := hz j
    exact Cong.same hx
  exact denom_of_cong (laws.product h₁ h₂ i)

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
