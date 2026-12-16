module

public import SarnakK.RaisingBridgeRealPath
public import SarnakK.RaisingBridgeRescale
public import SarnakK.RaisingBridgeFixedPeriod

/-!
# Splitting off the rational part of a horizontal character

On each class of the polynomial numerator modulo the common denominator
the right factor is an integer. The choice of a bounded remainder on
the left removes any need to conjugate the kernel by a rational point.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open MvPolynomial
open scoped Classical

open NumberField OrdinaryLaw PrimeTransfer ColourMatrix
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
variable {ι : Type} {s d : ℕ} {B : ℝ}

def shiftedPart (p : MvPolynomial ι ℤ) (a : Fin d) : MvPolynomial ι ℝ :=
  C (d:ℝ)⁻¹ * (MvPolynomial.map (Int.castRingHom ℝ) p - C (a.val:ℝ))

theorem shifted_degree {p : MvPolynomial ι ℤ} (hp : p.totalDegree ≤ s) (a : Fin d) :
    (shiftedPart p a).totalDegree ≤ s := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_sub_C_le _ _).trans ?_
  simpa [totalDegree] using
    (Finset.sup_le (s := (MvPolynomial.map (Int.castRingHom ℝ) p).support)
      (f := fun m => m.sum (fun _ n => n))
      (fun m hm => (le_totalDegree (support_map_subset _ p hm)).trans hp))

theorem shifted_eval (p : MvPolynomial ι ℤ) (a : Fin d) (x : ι → ℝ) :
    eval x (shiftedPart p a) =
    (eval₂Hom (Int.castRingHom ℝ) x p - a.val) / (d:ℝ) := by
  rw [shiftedPart,map_mul,eval_C,map_sub,eval_C,eval_map,div_eq_inv_mul]
  rfl

theorem shifted_bound {p : MvPolynomial ι ℤ} {q : MvPolynomial ι ℝ} {x : ι → ℝ}
    (a : Fin d) (hB : 0 ≤ B)
    (h : |d * eval x q - eval₂Hom (Int.castRingHom ℝ) x p| ≤ B) :
    |eval x (q - shiftedPart p a)| ≤ B+1 := by
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (Nat.zero_le a.val).trans_lt a.isLt
  have ha : (a.val:ℝ) ≤ d := by exact_mod_cast a.isLt.le
  have hd' : 0 < (d:ℝ) := zero_lt_one.trans_le hd
  rw [map_sub,shifted_eval,sub_div' hd'.ne',abs_div,abs_of_pos hd',div_le_iff₀ hd']
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [show (0:ℝ) ≤ a.val by positivity]

def polyResidue (e : Coordinates K) (p : MvPolynomial (Fin dK) ℤ) (hd : 0 < d)
    (n : 𝓞 K) : Fin d :=
  letI : NeZero d := ⟨hd.ne'⟩
  ⟨(eval (e n) p : ZMod d).val,ZMod.val_lt _⟩

theorem polyResidue_period (e : Coordinates K) (p : MvPolynomial (Fin dK) ℤ) (hd : 0 < d)
    (x y : 𝓞 K) (he : reduceLabel K d x = reduceLabel K d y) :
    polyResidue e p hd x = polyResidue e p hd y := by
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have hi : (Int.castRingHom (ZMod d)) ∘ (e x) =
      (Int.castRingHom (ZMod d)) ∘ (e y) := by
    funext i
    symm
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ d).mpr
    refine ⟨e t i,?_⟩
    rw [← Pi.sub_apply,← map_sub,ht,← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
  have hz : (eval (e x) p : ZMod d) = (eval (e y) p : ZMod d) := by
    change (Int.castRingHom (ZMod d)) _ = (Int.castRingHom (ZMod d)) _
    rw [eval₂_comp,eval₂_comp,hi]
  exact Fin.ext (congrArg ZMod.val hz)

theorem polyResidue_integral (e : Coordinates K) (p : MvPolynomial (Fin dK) ℤ)
    (hd : 0 < d) (n : 𝓞 K) {a : Fin d} (ha : polyResidue e p hd n = a) :
    ∃ z : ℤ, eval (rawTime e n) (shiftedPart p a) = z := by
  let : NeZero d := ⟨hd.ne'⟩
  have h : ((a.val:ℤ) : ZMod d) = (eval (e n) p : ZMod d) := by
    rw [← ha,Int.cast_natCast]
    exact ZMod.natCast_zmod_val _
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ d).mp h
  refine ⟨z,?_⟩
  rw [shifted_eval,show eval₂Hom (Int.castRingHom ℝ) (rawTime e n) p = (eval (e n) p : ℝ)
    from cast_eval p (e n),div_eq_iff (Nat.cast_ne_zero.mpr hd.ne'),mul_comm]
  exact_mod_cast hz

end SarnakK.Horizontal
