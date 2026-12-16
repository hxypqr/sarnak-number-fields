module

public import SarnakK.HeckeBridgePositiveIncrements

/-!
# An initial small box controls the whole smooth polynomial factor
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

open OrdinaryLaw Malcev
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {b p : 𝓞 K} {n h L : ℕ} {B R : ℝ} {f : 𝓞 K → ℝ}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "dK" => Module.finrank ℚ K

variable {G I : Type} [Group G] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]
    [Fintype I] {U : Subgroup (𝓞 K → G)} {X : G → I → ℝ}
    {g : 𝓞 K → G} {k C Q : ℕ}

theorem shrink_small (hL : 0 < L) :
    (C:ℝ) * (((D * (L / shrink d D k C Q):ℕ):ℝ) * ((totalStep d D k C Q:ℝ)/L)) < 1 := by
  let S := shrink d D k C Q
  have h : C * (D * (L/S) * totalStep d D k C Q) < L := by
    by_cases he : L / S = 0
    · simp [he,hL]
    apply lt_of_lt_of_le _ (Nat.mul_div_le L S)
    calc
      C * (D * (L/S) * totalStep d D k C Q)
          = (C*D*totalStep d D k C Q) * (L/S) := by ring
      _ < S*(L/S) := Nat.mul_lt_mul_of_pos_right (by unfold S shrink; omega) (Nat.pos_of_ne_zero he)
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_one (Nat.cast_pos.mpr hL)]
  exact_mod_cast h

theorem shrink_large (hl : smoothThreshold d D k C Q ≤ L) :
    (L:ℝ) ≤ (2*shrink d D k C Q:ℕ) * ((L/shrink d D k C Q:ℕ):ℝ) := by
  let S := shrink d D k C Q
  have hx : d+1 ≤ L / S := (threshold_large hl).2.2
  have hp : 0 < S := by unfold S shrink; omega
  have hh : L ≤ 2*S*(L/S) := by
    apply (Nat.lt_mul_div_succ L hp).le.trans
    calc
      S*(L/S+1) ≤ S*(2*(L/S)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact_mod_cast hh

/-- A single interpolation near zero avoids an iteration of the
polynomial group law along an arbitrarily long integer path. -/
theorem smooth_box (hu : Bundle.HasGrades e U) (hg : g ∈ U)
    (hf : ∀ f ∈ U, Profile e X d f)
    (hs : PositiveSmooth e L Q g) (h0 : g 0 = 1)
    (h : ∀ x, min 1 ‖X x‖ ≤ C*dist 1 x)
    (h' : ∀ x, dist 1 x ≤ k*‖X x‖)
    (hl : smoothThreshold d dK k C Q ≤ L) :
    BoxValues e X L (smoothRange d dK k C Q) g := by
  let m := L / shrink d dK k C Q
  obtain ⟨hL,_,hm⟩ := threshold_large hl
  have hml : m ≤ L := Nat.div_le_self _ _
  have hn := closed_increments hu hg hf hs h h' hl
  have hb : GridValues e X m 1 g := by
    intro t ht
    have ha : ClosedBox e m t := fun i => ⟨(ht i).1.le,(ht i).2⟩
    have hc := distance_origin (by positivity : (0:ℝ) ≤ (totalStep d dK k C Q:ℝ) / L)
      (fun x hx j => hn x (fun i => ⟨(hx i).1,(hx i).2.trans (Int.ofNat_le.mpr hml)⟩) j) ha
    rw [h0,dist_comm] at hc
    have hsmall := shrink_small (d := d) (D := dK) (k := k) (C := C) (Q := Q) (L := L)
      (by omega)
    exact (coord_near h hc hsmall).trans hsmall.le
  have hs' := GridValues.box (hf g hg) hm (Nat.cast_nonneg _) zero_le_one hb (shrink_large hl)
  simpa only [smoothRange,box_cast,mul_one] using hs'

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
