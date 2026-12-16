module

public import SarnakK.SignBridgeTransfer
public import SarnakK.SignBridgeHilbert
public import SarnakK.WeightedDescent

/-!
# The sign vector and its two transfer identities

The active coordinates, on which the signed vector is supported, can
be much smaller than the carrier needed for dilation. Only the tests
paired with the vector need to be supported on the active coordinates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable (Ω P T S : Finset (𝓞 K))

def mark (x : Space Ω) : Space Ω := project Ω (orderedMass P 1 * extend Ω x)

def multiplier : Space Ω →+ Space Ω :=
  weightMap fun n : ↥Ω => markAt T n.val

def signed (S : Finset (𝓞 K)) (n : 𝓞 K) : ℂ :=
  if n ∈ S then (weight .liouville n : ℂ) else 0

def vector : Space Ω := multiplier Ω T (project Ω (signed S))

theorem inner_multiplier (A B : Test) :
    inner ℝ (multiplier Ω T (project Ω A)) (multiplier Ω T (project Ω B)) =
      inner ℝ (project Ω A) (project Ω (top T * B)) := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [RCLike.inner_apply,RCLike.inner_apply,conj_trivial,conj_trivial]
  let a := project Ω A n
  let b := project Ω B n
  let r := Real.sqrt (markAt T n.val)
  change r*b * (r*a) = project Ω (top T * B) n * a
  have hb : project Ω (top T * B) n = markAt T n.val * b := by
    change (top T n.val * B n.val).re * Real.sqrt (OrdinaryLaw.mass n.val)
      / OrdinaryLaw.mass n.val = _
    rw [top,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change _ = markAt T n.val * ((B n.val).re * Real.sqrt (OrdinaryLaw.mass n.val)
        / OrdinaryLaw.mass n.val)
    ring
  rw [hb,show r*b*(r*a) = r^2*(b*a) by ring,
    show r^2 = _ from Real.sq_sqrt (markAt_nonneg T n.val),mul_assoc]

variable {Ω P T S} {Q : Finset (𝓞 K)} {A : 𝓞 K → ℂ}

theorem InWindow.top_mul (h : InWindow Ω A) (T : Finset (𝓞 K)) :
    InWindow Ω (top T * A) :=
  ⟨fun n => by simp [top,h.real],by simp [h.zero],fun n hn => by simp [h.outside n hn]⟩

theorem InWindow.norm_weighted (h : InWindow Ω A) (T : Finset (𝓞 K)) :
    ‖multiplier Ω T (project Ω A)‖^2 = testCross A (top T * A) := by
  rw [← real_inner_self_eq_norm_sq,inner_multiplier,(h.top_mul T).pair]

theorem signed_inWindow (h : S ⊆ Ω) : InWindow Ω (signed S) := by
  constructor
  · intro n
    unfold signed
    split <;> simp
  · simp [signed]
  · intro n hn
    simp [signed,mt (@h n) hn]

theorem score_eq (T : Finset (𝓞 K)) (hs : S ⊆ Ω) (ha : ∀ n ∉ S, A n = 0) :
    score (vector Ω T S) (multiplier Ω T) (project Ω A) = (pairing Ω (top T) A).re := by
  have hi := (signed_inWindow hs).top_mul T
  rw [score,vector,real_inner_comm,inner_multiplier,hi.pair]
  unfold testCross pairing PrimeTransfer.harmonic
  rw [tsum_eq_sum (s := Ω) (fun n hn => by simp [hi.outside n hn]),Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n ∈ S
  · have hc : normN n = (OrdinaryLaw.mass n : ℂ) := by
      simp only [normN,OrdinaryLaw.mass,Complex.ofReal_natCast]
    rw [hc,Complex.div_ofReal_re]
    simp only [Pi.mul_apply,top,signed,ite_eq_left hn,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,
      OrdinaryLaw.mass]
    ring
  simp [ha _ hn]

theorem Fits.transfer (h : Fits Ω P A) (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (ht : ∀ t ∈ T, Prime (Ideal.span {t}))
    (hd : Apart P T) (hs : S ⊆ Ω) (ha : ∀ n ∉ S, A n = 0)
    (hl : ∀ n ∉ S, lower P A n = 0) :
    score (vector Ω T S) (multiplier Ω T) ((band Ω P hne hp).lower (project Ω A)) =
      score (vector Ω T S) (multiplier Ω T) (mark Ω P (project Ω A)) := by
  rw [band_lower,mark,h.recover,score_eq T hs hl,score_eq T hs (fun n hn => by simp [ha n hn]),
    h.move hp (top T) (top_mul hp ht hd)]

theorem Fits.crossing (h : Fits Ω P A) (h' : Fits Ω Q A) (hne : P.Nonempty) (hne' : Q.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (ht : ∀ t ∈ T, Prime (Ideal.span {t})) (hd : Apart P Q)
    (hP : Apart P T) (hQ : Apart Q T) (hs : S ⊆ Ω)
    (hl : ∀ n ∉ S, lower P A n = 0) (hr : ∀ n ∉ S, lower Q A n = 0) :
    score (vector Ω T S) (multiplier Ω T)
        (mark Ω Q ((band Ω P hne hp).lower (project Ω A))) =
      score (vector Ω T S) (multiplier Ω T)
        (mark Ω P ((band Ω Q hne' hq).lower (project Ω A))) := by
  rw [band_lower,band_lower,h.recover,mark,mark,h.lower_inWindow.recover,
    h'.lower_inWindow.recover,score_eq T hs (fun n hn => by simp [hl n hn]),
    score_eq T hs (fun n hn => by simp [hr n hn]),
    h.swap h' hp hq hd _ (top_mul hp ht hP) (top_mul hq ht hQ)]

end SarnakK.WeightedDescent.Harmonic
