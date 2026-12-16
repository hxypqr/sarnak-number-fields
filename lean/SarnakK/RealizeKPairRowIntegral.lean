module

public import SarnakK.RealizeKPairRowBounds

/-!
# Common denominator for linear logarithmic images

Every map in the two row systems sends a rational coordinate path to
a rational scalar path with exactly the same prescribed denominator.
Only rank, degree and the two input denominators enter the formula.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting MvPolynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {p : Presentation} {M : Realization p}
    {s D A q m Q : ℕ} {h : NilSize M s D} {f : M.G → ℝ}

theorem log_lattice (h : NilSize M s D) {x : M.G} (hx : x ∈ M.lattice) (i : Fin p.dim) :
    ∃ z : ℤ, sampleDen s * logarithm h x i = (z:ℝ) := by
  choose z hz using fun n : ℕ => (h.integral _).mp (M.lattice.pow_mem hx (n+1)) i
  refine ⟨∑ n ∈ Finset.range (s+1), z n * sampleWeight s n,?_⟩
  rw [log_formula h,Lifting.Interpolation.blend,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [mul_left_comm,← sample_clear s n hn,hz,Int.cast_mul]

theorem RowAt.lattice (hf : RowAt h q A f) {x : M.G} (hx : x ∈ M.lattice) :
    ∃ z : ℤ, (sampleDen s:ℝ) * (q * f x) = z := by
  obtain ⟨y,_,he⟩ := hf
  choose z hz using log_lattice h hx
  refine ⟨∑ i, y i * z i,?_⟩
  rw [he,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,hz,Int.cast_mul]

def rowDen (r s q : ℕ) := fixedDen r s * (sampleDen s * q)

theorem rowDen_pos (r s : ℕ) (hq : 0 < q) : 0 < rowDen r s q :=
  Nat.mul_pos (fixedDen_pos _ _) (Nat.mul_pos (sampleDen_pos _) hq)

theorem RowAt.integral (e : Coordinates K) (hf : RowAt h q A f) (hq : 0 < q) :
    ∃ P : MvPolynomial (Fin p.dim) ℤ, P.totalDegree ≤ s ∧
      ∀ x, (rowDen p.dim s q:ℝ) * f x = eval₂Hom (Int.castRingHom ℝ) (M.law.coord x) P := by
  obtain ⟨P,hP,he⟩ := hf.polynomial e hq
  let R := C ((sampleDen s:ℝ)*q) * P
  have hr : R.totalDegree ≤ s := (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hP)
  have hi (v : Space p.dim) (hv : ∀ i, ∃ n : ℕ, n ≤ s ∧ v i = n) : ∃ z : ℤ, eval v R = z := by
    let x := M.law.coord.symm v
    have hx : x ∈ M.lattice := by
      apply (h.integral _).mpr
      intro i
      obtain ⟨n,_,hn⟩ := hv i
      exact ⟨n,by simp [x,hn]⟩
    simpa only [R,map_mul,eval_C,mul_assoc,he,x,Equiv.apply_symm_apply] using hf.lattice hx
  obtain ⟨P',hP',he'⟩ := (integral_approx (Fin p.dim) s).choose_spec.2 _ hr hi
  refine ⟨P',hP',fun x => ?_⟩
  rw [← he',he]
  simp only [R,map_mul,eval_C,rowDen,fixedDen,Nat.cast_mul,mul_assoc]

theorem int_poly_congr {I : Type} {X Y : I → ℝ} (P : MvPolynomial I ℤ)
    (hd : P.totalDegree ≤ s) (hxy : ∀ i, Cong m Q (X i) (Y i)) :
    Cong m (Q^s) (eval₂Hom (Int.castRingHom ℝ) X P) (eval₂Hom (Int.castRingHom ℝ) Y P) := by
  let U := MvPolynomial.map (Int.castRingHom ℚ) P
  have hh : Height 1 s U := by
    refine ⟨Finset.sup_le fun _ hm => (le_totalDegree (support_map_subset _ _ hm)).trans hd,?_⟩
    intro k _
    refine ⟨P.coeff k,?_⟩
    simp [U,coeff_map]
  have he (x : I → ℝ) : eval₂Hom (Int.castRingHom ℝ) x P =
      U.eval₂ (algebraMap ℚ ℝ) x := by unfold U; rw [eval₂_map]; rfl
  rw [he,he]
  simpa only [one_mul] using hh.eval hxy

theorem RowAt.congr (e : Coordinates K) (hf : RowAt h q A f) (hq : 0 < q)
    {x y : M.G} (hxy : Related M.law.coord m Q x y) :
    Cong m (Q^s * rowDen p.dim s q) (f x) (f y) := by
  obtain ⟨P,hP,he⟩ := hf.integral e hq
  have hh := int_poly_congr P hP hxy
  rw [← he,← he] at hh
  unfold Cong at *
  simpa only [Nat.cast_mul,mul_assoc] using hh

end SarnakK.PrimeTransfer.MarkWave.NilPair
