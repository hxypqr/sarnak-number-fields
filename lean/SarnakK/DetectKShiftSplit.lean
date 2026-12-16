module

public import SarnakK.DetectKUnscale

/-! # A componentwise Weyl estimate uniform over large affine subcubes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}


variable {a : 𝓞 K} {N : ℕ}

def shiftCost (e : Coordinates K) (j B : ℕ) :=
  B^(points e j).card*j.factorial*B^j +
    dK^j*(j*2^j*((2*B)^j*(2^j*B^((points e j).card+1))))

theorem Cost.shift (e : Coordinates K) (j : ℕ) {u : ℕ → ℕ} (h : Cost u) :
    Cost (fun M => shiftCost e j (u M)) :=
  (((h.pow (points e j).card).mul (const j.factorial)).mul (h.pow j)).add
    ((const (dK^j)).mul ((const (j*2^j)).mul
      ((((const 2).mul h).pow j).mul ((const (2^j)).mul (h.pow ((points e j).card+1))))))

set_option maxHeartbeats 700000 in
theorem shift_split (hj : j ≤ d) (hf : (Terms.monomials e d).Spans f)
    (ha : ‖rawTime e a‖ ≤ L) (hq : 0 < q) (hq' : q ≤ B)
    (hL : 0 < L) (hN : 0 < N) (hn : L ≤ B*N)
    (hit : ∀ t ∈ points e j, Bound N j B (part d j (f ∘ site a q) t)) :
    Split e d L (shiftCost e j B) (shiftedPart d j q a f) := by
  let F := part d j (f ∘ site a q)
  obtain ⟨p,hp,hp',hh⟩ := joint (points e j) (fun _ => j) F hit
  obtain ⟨u,v,he,hv,hw⟩ := extract (part_form (site_span hf a q) j) hp hN hh
  let R := diag e v
  let W := (2:ℝ)^j * B^((points e j).card+1)
  have h₁ (i) : ((2*L:ℕ):ℝ)^j * |u i-v i| ≤ (2*(B:ℝ))^j*W := by
    calc
      _ ≤ (2*(B:ℝ)*N)^j * |u i-v i| := by
        have he' : ((2*L:ℕ):ℝ) ≤ 2*(B:ℝ)*N := by
          rw [mul_assoc]
          exact_mod_cast Nat.mul_le_mul_left 2 hn
        gcongr
      _ ≤ _ := by
        rw [mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hw i) (by positivity)
  have hr : Rational (p*j.factorial) R := rational_diag e hv
  refine ⟨p*j.factorial*q^j,by positivity,?_,retract R a (q^j),
    retract_span ((diag_form e v).1.raise hj) _ _,by simp [retract],
    retract_rational hr _ (by positivity),?_⟩
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ hp') (Nat.pow_le_pow_left hq' j)).trans
      (Nat.le_add_right _ _)
  have hs := retract_regular ha (pow_pos hq j) (diag_lip (e := e) (by positivity) h₁)
  simp only [Nat.cast_pow,← he] at hs
  refine hs.mono ?_
  unfold W shiftCost
  push_cast
  exact le_add_of_nonneg_left (by positivity)

end SarnakK.PrimeTransfer.MarkWave.Weyl
