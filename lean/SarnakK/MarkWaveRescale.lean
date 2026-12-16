module

public import SarnakK.MarkWaveCoordinateLaws

/-!
# Rescaling a rational polynomial by a common integer

Each homogeneous coefficient of degree j is multiplied by t^j/t.
Both numerator and denominator have bounds independent of the
number of variables.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open MvPolynomial NumberField Malcev
open scoped Classical BigOperators

variable {I : Type} {s b t j : ℕ} {p : MvPolynomial I ℚ}

def dilationCost (s b t : ℕ) := b*t^(s+1)

def adjust (t j : ℕ) (q : ℚ) : ℚ := q * t^j / t

theorem adjust_bounds {q : ℚ} (ht : 0 < t) (hj : j ≤ s)
    (hn : q.num.natAbs ≤ b) (hd : q.den ≤ b) :
    (adjust t j q).num.natAbs ≤ dilationCost s b t ∧
    (adjust t j q).den ≤ dilationCost s b t := by
  by_cases hq : q = 0
  · subst q
    have ht' := Nat.le_mul_of_pos_right b (pow_pos ht (s+1))
    simpa [adjust,dilationCost] using hd.trans ht'
  let u : ℤ := q.num * (t:ℤ)^j
  let v : ℤ := (q.den:ℤ) * t
  have he : adjust t j q = Rat.divInt u v := by
    rw [Rat.divInt_eq_div,adjust]
    simp only [u,v,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    conv_lhs => rw [← q.num_div_den]
    ring
  have hu : u ≠ 0 := mul_ne_zero (by simpa using hq) (by positivity)
  have hv : v ≠ 0 := mul_ne_zero (by exact_mod_cast q.den_ne_zero) (by positivity)
  rw [he]
  constructor
  · refine (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ hv) hu).trans ?_
    simp only [u,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.mul_le_mul hn (Nat.pow_le_pow_right ht (by omega))
  have hh := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd u v) hv
  rw [Int.natAbs_natCast] at hh
  refine hh.trans ?_
  simp only [v,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul hd (Nat.le_self_pow (by omega) _)

def dilate (t : ℕ) (p : MvPolynomial I ℚ) : MvPolynomial I ℚ :=
  ∑ a ∈ p.support, monomial a (adjust t (a.sum fun _ j => j) (p.coeff a))

theorem coeff_dilate (t : ℕ) (p : MvPolynomial I ℚ) (a : I →₀ ℕ) :
    (dilate t p).coeff a = adjust t (a.sum fun _ j => j) (p.coeff a) := by
  rw [dilate,coeff_sum,Finset.sum_eq_single a,coeff_monomial,ite_eq_left rfl]
  · intro b _ hb
    rw [coeff_monomial,ite_eq_right hb]
  intro ha
  have hh : p.coeff a = 0 := by simpa [mem_support_iff] using ha
  simp [hh,adjust]

theorem dilate_size (h : PolySize s b p) (ht : 0 < t) :
    PolySize s (dilationCost s b t) (dilate t p) := by
  have hd : (dilate t p).support ⊆ p.support := by
    intro a ha
    rw [mem_support_iff,coeff_dilate] at ha
    rw [mem_support_iff]
    intro he
    simp [he,adjust] at ha
  have hh (a : I →₀ ℕ) : ((dilate t p).coeff a).num.natAbs ≤ dilationCost s b t ∧
      ((dilate t p).coeff a).den ≤ dilationCost s b t := by
    rw [coeff_dilate]
    by_cases ha : a ∈ p.support
    · exact adjust_bounds ht ((le_totalDegree ha).trans h.degree) (h.num a) (h.den a)
    have he : p.coeff a = 0 := by simpa [mem_support_iff] using ha
    simpa only [he,show ∀ j, adjust t j 0 = 0 from by simp [adjust]] using
      (adjust_bounds ht (Nat.zero_le s) (h.num a) (h.den a))
  exact ⟨(totalDegree_le_of_support_subset hd).trans h.degree,fun a => (hh a).1,fun a => (hh a).2⟩

theorem eval_dilate (t : ℕ) (p : MvPolynomial I ℚ) (x : I → ℝ) :
    (dilate t p).eval₂ (algebraMap ℚ ℝ) x =
      p.eval₂ (algebraMap ℚ ℝ) (fun i => (t:ℝ) * x i) / t := by
  rw [dilate,eval₂_sum,eval₂_eq,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval₂_monomial]
  simp only [adjust,map_div₀,map_mul,map_pow,map_natCast,Finsupp.prod,Finsupp.sum,
    mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

end SarnakK.PrimeTransfer.MarkWave
