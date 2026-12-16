module

public import SarnakK.BallCodes

/-!
# Building the common frame

No primality, enclosure, quotient, or entropy data remain to be
supplied to the frame after choosing the codes on a ball.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open Filter Topology NumberField PrimeTransfer PrimeClasses
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K}
    (D : BallCodes A) (e : Coordinates K) (k : ℕ)

def BallCodes.frame : RowFrame e k where
  T := A.T ∘ D.P
  inh := D.available
  qsingle n := A.single (D.P n)
  qall n := A.period (D.P n)
  J := D.J
  codes := D.codes
  oneCode := D.oneCode
  f := D.f
  P := D.P
  H n := (A.enclosure e).choose * D.P n + 1
  r n := (((A.enclosure e).choose * D.P n : ℕ) : ℝ)
  side := centredSide
  offset := centredOffset e
  m := k
  order := by omega
  large := D.large
  diverges := tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
    (fun n => Nat.le_mul_of_pos_left (D.P n) (A.enclosure e).choose_spec.1) D.large)
  grows := centredSide_tendsto
  enclosure := ⟨((A.enclosure e).choose : ℝ) + 1,by positivity,
    D.large.eventually (A.enclosure e).choose_spec.2⟩
  prime := Eventually.of_forall fun n p hp => (A.bounds _ p hp).1
  distinct := Eventually.of_forall fun n => A.inj (D.P n)
  lower := by
    refine ⟨2,by norm_num,Eventually.of_forall fun n p hp => ?_⟩
    apply le_trans _ (A.bounds (D.P n) p hp).2.1
    have hn : 0 ≤ (D.P n : ℝ) ^ Module.finrank ℚ K := by positivity
    linarith
  upperNorm := ⟨5/4,by norm_num,Eventually.of_forall fun n i =>
    (A.bounds (D.P n) i.val i.property).2.2⟩
  entropy := D.entropy
  bounded := D.bounded

theorem BallCodes.frame_count :
    LogPrimeAsymptotic (D.frame e k).T (D.frame e k).P :=
  A.cofinal D.large

theorem BallCodes.frame_forms (hv : KaiVolumeInput K (centredBox e) k) :
    KaiVolumeInput K (translateWindow (fun R => cube e ((D.frame e k).side R + 1))
      (D.frame e k).offset) k := hv

end SarnakK.Hecke
