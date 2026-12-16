module

public import SarnakK.RealizeKPairRowIntegral

/-!
# Pullback of horizontal obstructions along both vertex maps

Surjectivity prevents any nonzero horizontal integer row from
vanishing on pullback. The same construction applies on the right
after the automorphism. Its scale is a positive bounded integer.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev SimLift KernelGrowth MvPolynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {p : Presentation} {M : Realization p}
    {s D A q r a b k : ℕ} {h : NilSize M s D} {f : M.G → ℝ}
    {L : SkewLaw r} {π : M.G → (Fin r → ℝ) × ℝ}

def pairScalar (π : M.G → (Fin r → ℝ) × ℝ) (w : Fin r → ℤ) (x : M.G) :=
  ∑ i, (w i:ℝ) * (π x).1 i

theorem LinearQuotient.scalar_nonzero (Q : LinearQuotient h L q A π)
    {w : Fin r → ℤ} (hw : w ≠ 0) : ∃ x, pairScalar π w x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  obtain ⟨x,hx⟩ := Q.onto (Pi.single i 1)
  change (π x).1 = Pi.single i 1 at hx
  refine ⟨x,?_⟩
  unfold pairScalar
  rw [hx,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simpa using hi
  intro j _ hji
  rw [Pi.single_eq_of_ne hji,mul_zero]

theorem LinearQuotient.scalar_add (Q : LinearQuotient h L q A π)
    (w : Fin r → ℤ) (x y : M.G) :
    pairScalar π w (x*y) = pairScalar π w x + pairScalar π w y := by
  simp only [pairScalar,Q.map_mul,TwoStep.mul,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem LinearQuotient.scalar_row (Q : LinearQuotient h L q (D^a) π)
    (hr : r ≤ D) {w : Fin r → ℤ} (hw : ∀ i, (w i).natAbs ≤ D^k) :
    RowAt h q (D^(1+(k+a))) (pairScalar π w) := by
  have hf : ∀ i, ∃ z : Fin p.dim → ℤ, (∀ j, (z j).natAbs ≤ D^a) ∧
      ∀ x, (q:ℝ)*(π x).1 i = ∑ j, (z j:ℝ)*logarithm h x j := Q.first
  choose z hz he using hf
  refine ⟨fun j => ∑ i, w i * z i j,fun j => ?_,fun x => ?_⟩
  · refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin r, D^k * D^a := Finset.sum_le_sum fun i _ => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hw i) (hz i j)
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,pow_add D 1,pow_one,pow_add]
        exact Nat.mul_le_mul_right _ hr
  simp only [pairScalar,Finset.mul_sum,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,he,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)

theorem RowAt.grid (hf : RowAt h q (D^a) f) (hd : Ready p.dim s D)
    {x : M.G} (hx : ‖M.law.coord x‖ ≤ D) (hi : x ∈ M.lattice) :
    IntegerSize D (gridPower s a) ((sampleDen s:ℝ) * (q * f x)) := by
  obtain ⟨z,hz,he⟩ := hf
  rw [he,Finset.mul_sum]
  refine IntegerSize.sum _ (by simpa using hd.dim) _ ?_
  intro i _
  rw [mul_left_comm]
  exact (IntegerSize.of_abs (hz i)).mul (log_grid ⟨h,hd.two,hd.degree,hd.card⟩ hd.threshold hx hi _)

def pullPower (n s a b : ℕ) := (gridPower s a * 2) * ((s+1)^n) + (1+b)

theorem RowAt.form (e : Coordinates K) (hf : RowAt h q (D^a) f) (hq : 0 < q)
    (hq' : q ≤ D^b) (hd : Ready p.dim s D) (ht : sampleDen s ≤ D)
    (ha : ∀ x y, f (x*y) = f x + f y) (hn : ∃ x, f x ≠ 0) :
    ∃ (c : ℕ) (W : HorizontalForm M s (D^formPower p.dim s a)), 0 < c ∧
      c ≤ D^pullPower p.dim s a b ∧ ∀ x, W.value x = c * f x := by
  let χ (x : M.G) := (sampleDen s:ℝ) * (q * f x)
  have ha' (x y) : χ (x*y) = χ x + χ y := by simp only [χ,ha,mul_add]
  obtain ⟨x,hx⟩ := hn
  have hn' : ∃ y, χ y ≠ 0 := ⟨x,mul_ne_zero (Nat.cast_ne_zero.mpr (sampleDen_pos s).ne')
    (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') hx)⟩
  obtain ⟨P,hP,he⟩ := hf.polynomial e hq
  let U := C ((sampleDen s:ℝ)*q) * P
  have hu : U.totalDegree ≤ s := (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hP)
  have hu' (y) : χ y = eval (M.law.coord y) U := by simp only [U,χ,he,map_mul,eval_C,mul_assoc]
  have hD : D ≤ D^gridPower s a := Nat.le_self_pow (by unfold gridPower; omega) _
  have h₀ : 1 ≤ D := le_trans (by decide) hd.two
  have hi (v : Space p.dim) (hv : ∀ i, ∃ n : ℕ, n ≤ s ∧ v i = n) :
      ∃ z : ℤ, χ (M.law.coord.symm v) = z ∧ |(z:ℝ)| ≤ (D^gridPower s a:ℕ) := by
    rw [Nat.cast_pow]
    apply hf.grid hd
    · rw [Equiv.apply_symm_apply]
      apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
      intro i
      obtain ⟨n,hn,he⟩ := hv i
      rw [he,Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hn.trans (Nat.le_of_succ_le hd.degree)
    apply (h.integral _).mpr
    intro i
    obtain ⟨n,_,he⟩ := hv i
    exact ⟨n,by simp [he]⟩
  obtain ⟨c,W,hc,hc',hw⟩ := HorizontalForm.of_grid ha' hn' hu hu' (h₀.trans hD)
    (hd.interpolate.trans hD) hi
  rw [formPower,pow_mul D _ (HorizontalForm.clearExponent _ _),pow_mul D _ 2]
  refine ⟨c*(sampleDen s*q),W,Nat.mul_pos hc (Nat.mul_pos (sampleDen_pos _) hq),?_,?_⟩
  · rw [pullPower,pow_add D _ (1+b),pow_mul D _ ((s+1)^p.dim),pow_mul D _ 2,pow_add D 1,pow_one]
    exact Nat.mul_le_mul hc' (Nat.mul_le_mul ht hq')
  intro y
  simp only [hw,χ,Nat.cast_mul,mul_assoc]

end SarnakK.PrimeTransfer.MarkWave.NilPair
