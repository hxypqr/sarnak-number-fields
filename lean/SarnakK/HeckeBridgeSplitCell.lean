module

public import SarnakK.HeckeBridgeSplitBounds
public import SarnakK.HeckeBridgeProjectedPull
public import SarnakK.HeckeBridgeJetSizes

/-!
# Uniform affine pullback on a rational quotient of homogeneous coordinates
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

open SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag

namespace SplitFrame
variable {L : SplitFrame I D} {R : ℕ} {a : ↥P} {r : PrimeAlphabet P a}

def affineRadius (e : Coordinates K) (s R : ℕ) := 1 + R*componentRadius e s

theorem affine_bound (hc : Expansion e P i R) (hh : 0 < h)
    {t : 𝓞 K} (ht : ‖rawTime e t‖ ≤ (componentRadius e s:ℝ)*h) :
    ‖rawTime e (site (origin e (2^i*h) P a r) a.val t)‖ ≤
      (affineRadius e s R:ℝ)*(2^i*h:ℕ) := by
  rw [site,map_add,← timeMul_raw]
  apply (norm_add_le _ _).trans
  have ho := cube_raw e (origin_mem e P a r (by positivity : 0 < 2^i*h))
  have hm := ((timeMul e a.val).le_opNorm (rawTime e t)).trans
    (mul_le_mul (hc a) ht (norm_nonneg _) (by positivity))
  rw [affineRadius,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  refine add_le_add ho (hm.trans_eq ?_)
  simp only [Nat.cast_mul]; ring

local notation "dK" => Module.finrank ℚ K

def actBound (z s C r : ℕ) := (1+readBound s C * writeBound z s r) * readDen s C

def restriction (L : SplitFrame I D) (e : Coordinates K) (s : ℕ) (P : Finset (𝓞 K))
    (i h : ℕ) (a : ↥P) (r : PrimeAlphabet P a) :=
  L.action e s (origin e (2^i*h) P a r) a.val

theorem Controlled.action (hc : L.Controlled s C) (hr : Expansion e P i R) (hh : 0 < h) :
    (Rows.jet e s D).Action P (2^i*h) h (actBound dK s C (affineRadius e s R))
      (L.restriction e s P i h) where
  leading a r j x hx b t := congrFun (L.leading hx _ _ t) b
  smooth a r W x hx := by
    have h₁ := hc.write_small (R := affineRadius e s R) (by positivity : 0 < 2^i*h) hx
    have h₂ : Fields.Small (Fields.subst e s I (origin e (2^i*h) P a r) a.val
        (L.realize e s x)) h (componentRadius e s)
        (writeBound dK s (affineRadius e s R) * W) :=
      fun t ht => h₁ _ (affine_bound hr hh ht)
    apply (hc.read_small h₂).mono
    rw [← mul_assoc]
    have hp : 0 < readDen s C := Nat.mul_pos hc.pos (blendDen_pos s)
    exact Nat.mul_le_mul_right W ((Nat.le_add_left _ 1).trans (Nat.le_mul_of_pos_right _ hp))
  rational a r q x hx := by
    have h₁ := hc.write_rational hx
    have h₂ : Fields.Rational (Fields.subst e s I (origin e (2^i*h) P a r) a.val
        (L.realize e s x)) q := fun t => h₁ _
    exact (hc.read_rational h₂).enlarge (mul_dvd_mul_right (dvd_mul_left _ _) _)

end SplitFrame
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
