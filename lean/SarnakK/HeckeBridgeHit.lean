module

public import SarnakK.HeckeBridgeWindowScale
public import SarnakK.HeckeBridgeDescent

/-!
# Resonance gives one fixed-character test on a long cube
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

open Hecke OrdinaryLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
variable {e : Coordinates K} {p : 𝓞 K} {q L H N : ℕ}

open Vertical LiftScale

namespace LiftProblem
variable {P : Finset (𝓞 K)} {u D h i B : ℕ}

def Controlled (p : LiftProblem (cubeClasses e P N)) (u : ℕ) : Prop :=
  ∃ m ≤ u, ∃ s : p.X → Fin m → ℝ, (∀ x, ‖s x‖ ≤ 1) ∧
    ∀ F ∈ p.tests, Allowed e N s u F

def UniqueRow (p : LiftProblem (cubeClasses e P N)) : Prop :=
  ∃ x ∈ p.orbit, ∀ d r, ∀ y ∈ p.rows d r, ∀ v, y v = x v.val

theorem Controlled.terminal [∀ d, Fintype (PrimeAlphabet P d)]
    {p : LiftProblem (cubeClasses e P N)} (h : p.Controlled u)
    (hx : p.UniqueRow) (hb : BaseCase e i u P N) :
    p.comparison (ratio K i) (u:ℝ)⁻¹ := by
  obtain ⟨m,hm,s,hs,hf⟩ := h
  obtain ⟨x,hx,hy⟩ := hx
  exact hb hm hs hx hy hf

variable {p a : LiftProblem (cubeClasses e P (2^i*h))} {d : ↥P} {r : PrimeAlphabet P d}
local notation "W" => Slice (cubeClasses e P (2^i*h)) d r

/-- The test is frozen at one site v and has one nonzero frequency.
The embedded cube is described in the local integral coordinates by
`FullCube.shift`. -/
def Central.hit (c : Central p a) (u L : ℕ)
    (F : ↥(cube e (2^i*h)) → p.X → ℝ) (y : W → p.X) : Prop :=
  ∃ k : ℤ, k ≠ 0 ∧ |k| < (height u:ℤ) ∧ ∃ q : ℕ, 0 < q ∧ q ≤ u ∧
    ∃ (v : W) (T : ↥(cube e L) → W), FullCube e P (2^i*h) d r q L v T ∧
      (gain u:ℝ)⁻¹ < ‖𝔼 t, c.shift.project k (F v.val) (y (T t))‖

theorem Central.hit_of_resonant [∀ d, Fintype (PrimeAlphabet P d)]
    (c : Central p a) (w : WindowScale e P i h u D B L)
    (hp : p.Controlled u) (hu : 0 < u) (hL : c.L ≤ u)
    {F : ↥(cube e (2^i*h)) → p.X → ℝ} (hF : F ∈ p.tests) {y : W → p.X}
    (hr : c.resonant (u:ℝ)⁻¹ F y) : c.hit u L F y := by
  obtain ⟨k,hk,hk',he⟩ := hr
  obtain ⟨m,_,s,_,hs⟩ := hp
  have h₁ := vertical_cutoff c.L_nonneg hL
  have h₂ := (vertical_gain c.L_nonneg hL hu).trans_lt he
  have : Nonempty W := (w.packed d r).nonempty
  exact ⟨k,hk,hk'.trans_le (Int.ofNat_le.mpr h₁),
    frozen_cube (w.packed d r) c.shift (hs F hF) (c.continuous F hF)
      (rays_pos dK hu) w.pos (inv_pos.mpr (Nat.cast_pos.mpr (gain_pos hu))) (w.small d)
      (boundary dK hu) (LiftScale.variation dK hu) y k h₂⟩

end LiftProblem
end SarnakK.PrimeTransfer.MarkWave
