module

public import SarnakK.RealizeKPairPolynomial
public import SarnakK.RaisingBridgeVerticalRational

/-!
# Integral grid control for the projected character

The interpolation weights depend only on s. A single fixed multiple
of the logarithm therefore takes integral values on the lattice, with
polynomial growth measured on the bounded interpolation grid.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev KernelGrowth
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D a b : ℕ} {j : Fin p.dim}

def sampleDen (s : ℕ) :=
  ∏ i ∈ Finset.range (s+1), (Lifting.Interpolation.gridWeight s 1 i).den

theorem sampleDen_pos (s : ℕ) : 0 < sampleDen s :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

def sampleWeight (s i : ℕ) : ℤ :=
  let q := Lifting.Interpolation.gridWeight s 1 i
  (↑(sampleDen s / q.den):ℤ) * q.num

def sampleThreshold (s : ℕ) :=
  (Finset.range (s+1)).sup (fun i => (sampleWeight s i).natAbs)

theorem sample_clear (s i : ℕ) (hi : i ∈ Finset.range (s+1)) :
    (sampleWeight s i:ℝ) = sampleDen s * (Lifting.Interpolation.gridWeight s 1 i:ℝ) := by
  let q := Lifting.Interpolation.gridWeight s 1 i
  have hd : q.den ∣ sampleDen s :=
    Finset.dvd_prod_of_mem (fun l => (Lifting.Interpolation.gridWeight s 1 l).den) hi
  let k := sampleDen s / q.den
  have he : (k:ℚ) * q.num = sampleDen s * q := by
    rw [← q.den_mul_eq_num,← mul_assoc,← Nat.cast_mul,show k*q.den = _ from Nat.div_mul_cancel hd]
  simpa only [map_mul,map_natCast,map_intCast,Int.cast_mul,Int.cast_natCast,
    Rat.coe_castHom,q,k,sampleWeight] using congrArg (Rat.castHom ℝ) he

def IntegerSize (D b : ℕ) (x : ℝ) :=
  ∃ z : ℤ, x = z ∧ |(z:ℝ)| ≤ (D:ℝ)^b

theorem IntegerSize.of_abs {z : ℤ} (h : z.natAbs ≤ D^b) : IntegerSize D b z := by
  refine ⟨z,rfl,?_⟩
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast h

theorem IntegerSize.mul {x y : ℝ} (hx : IntegerSize D a x) (hy : IntegerSize D b y) :
    IntegerSize D (a+b) (x*y) := by
  obtain ⟨z,rfl,hz⟩ := hx
  obtain ⟨w,rfl,hw⟩ := hy
  refine ⟨z*w,by rw [Int.cast_mul],?_⟩
  rw [Int.cast_mul,abs_mul,pow_add]
  exact mul_le_mul hz hw (abs_nonneg _) (by positivity)

theorem IntegerSize.sum {I : Type} (S : Finset I) (hc : S.card ≤ D)
    (f : I → ℝ) (h : ∀ i ∈ S, IntegerSize D b (f i)) :
    IntegerSize D (b+1) (∑ i ∈ S, f i) := by
  unfold IntegerSize at h
  choose! z hz hb using h
  refine ⟨∑ i ∈ S, z i,?_,?_⟩
  · rw [Int.cast_sum]
    exact Finset.sum_congr rfl hz
  rw [Int.cast_sum,pow_succ']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

def logPower (s : ℕ) := (pairExp s (curveHeight s) + 1) + 1

theorem log_grid (h : Good M s D) (ht : sampleThreshold s ≤ D)
    {x : M.G} (hx : ‖M.law.coord x‖ ≤ D) (hl : x ∈ M.lattice) (i : Fin p.dim) :
    IntegerSize D (logPower s) (sampleDen s * logarithm h.size x i) := by
  rw [log_formula h.size,Lifting.Interpolation.blend,Finset.mul_sum]
  refine IntegerSize.sum _ (by rw [Finset.card_range]; exact h.degree) _ ?_
  intro n hn
  have he : 1 ≤ curveHeight s :=
    (coordOrder_pos s 0).trans (Finset.le_sup (f := coordOrder s)
      (Finset.mem_range.mpr (Nat.succ_pos s)))
  have hs : ‖M.law.coord (x^(n+1))‖ ≤ (D:ℝ)^pairExp s (curveHeight s) := by
    rw [pow_succ]
    exact h.product (h.power_size hx (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
      (hx.trans (le_self_pow₀ h.one (Nat.ne_zero_of_lt he)))
  have hc : (sampleWeight s n).natAbs ≤ D :=
    (Finset.le_sup (f := fun l => (sampleWeight s l).natAbs) hn).trans ht
  rw [mul_left_comm,← sample_clear s n hn]
  refine IntegerSize.mul ?_ (IntegerSize.of_abs (b := 1) (by rwa [pow_one]))
  obtain ⟨z,hz⟩ := (h.size.integral _).mp (M.lattice.pow_mem hl (n+1)) i
  refine ⟨z,hz,?_⟩
  rw [← hz,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans hs

end SarnakK.PrimeTransfer.MarkWave.NilPair
