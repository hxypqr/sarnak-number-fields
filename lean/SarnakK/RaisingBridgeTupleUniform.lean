module

public import SarnakK.RaisingBridgeTupleChange
public import SarnakK.RaisingBridgeTupleEnvelope
public import SarnakK.RaisingBridgeCutRows

/-!
# Uniform deletion on the primary period

A separate pair of cut words is allowed at every translated box.
One nonnegative envelope works simultaneously for all such pairs
and has small uniform mean over the resolved primary period.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

namespace Ordered

variable {P : Finset (𝓞 K)} {J : ℕ}

open scoped ComplexConjugate
variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k h : ℕ} {C W R t δ η : ℝ}

def LocalEnvelope (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k h : ℕ)
    (P : Finset (𝓞 K)) (J : ℕ) (b : 𝓞 K → ℝ) : Prop :=
  (∀ x, 0 ≤ b x) ∧ ∀ x, ∀ f ∈ cutWords e S k h, ∀ g ∈ cutWords e S k h,
    ‖∑ v : ↥(cube e h), (orderedMass P J (x+v.val)-1) * (f v * conj (g v))‖ ≤ b x

variable [∀ p : ↥P, Fintype (𝓞 K ⧸ (principalRow P p)^J)]

def PeriodEnvelope (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k h : ℕ)
    (P : Finset (𝓞 K)) (J : ℕ) [∀ p : ↥P, Fintype (𝓞 K ⧸ (principalRow P p)^J)]
    (η : ℝ) : Prop :=
  ∃ b : Profile P J → ℝ, (∀ z, 0 ≤ b z) ∧
    (𝔼 z, b z) ≤ (h:ℝ)^dK * η ∧ LocalEnvelope e S k h P J (fun x => b (profile P J x))

theorem period_envelope (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hn : P.Nonempty)
    (hi : Coprime P) (hJ : 0 < J)
    (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1)
    (hc : 0 ≤ C) (hh : 0 < h) (hrow : RowBound e P h C)
    (hr : 0 < R) (hw : (R/realMass P)^J ≤ W)
    (ht : 0 < t) (hs : t*(2*C*W/(h:ℝ)^dK) ≤ 1/2)
    {D : Type} [Fintype D] (net : SignedCover (cutWords e S k h) D δ)
    (hd : 0 ≤ δ)
    (hcost : 2*(noise P.card (Fintype.card (D × D)) (2*C*W/(h:ℝ)^dK) t +
      2*((J+realMass P)/R)) + 4*δ ≤ η) :
    PeriodEnvelope e S k h P J η := by
  let x (z : Profile P J) (v : ↥(cube e h)) := ‖orderedMass P J (representative hi z+v.val)‖
  let y (z : Profile P J) (v : ↥(cube e h)) := clipped P J W (representative hi z+v.val)
  have hn' : Nonempty ↥(cube e h) := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_coe,card_cube]
    positivity
  have hm := realMass_pos hn hp
  have hw' : 0 ≤ W := (show 0 ≤ (R/realMass P)^J by positivity).trans hw
  have hl : (𝔼 z, 𝔼 v, |x z v-y z v|) ≤ (J+realMass P)/R := by
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun v _ => loss_mean hp hn hi hJ hr hw v.val
  obtain ⟨b,hb,havg,hpoint⟩ := product_envelope x y (fun _ _ => norm_nonneg _)
    (fun v => mass_mean hp hn hi v.val) hl (by positivity) ht hs
    (clipped_change hp hi hw' hrow) net (cutWords_unit hu) hd
  rw [Fintype.card_coe,card_cube,Nat.cast_pow,Fintype.card_coe] at havg
  refine ⟨b,hb,havg.trans (mul_le_mul_of_nonneg_left hcost (by positivity)),fun _ => hb _,?_⟩
  intro a f hf g hg
  have h := hpoint (profile P J a) f hf g hg
  simpa only [statistic,x,rep_density hp hi,Complex.ofReal_sub,Complex.ofReal_one,
    orderedMass_norm_cast] using h

end Ordered
end SarnakK.PrimeTransfer
