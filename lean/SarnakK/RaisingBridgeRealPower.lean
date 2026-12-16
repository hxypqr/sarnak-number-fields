module

public import SarnakK.RaisingBridgeFlowDegree
public import SarnakK.MarkWaveExact

/-!
# The real one-parameter subgroup through each lattice generator

The exact power identity on the integer lattice suffices. Polynomial
interpolation gives the group law on all real parameters, and the
graded multiplication law bounds each coordinate degree.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.PowerPath
open Polynomial Malcev
open scoped Classical

variable {p : Presentation} (M : Realization p) (j : Fin p.dim)

def linePoly (i : Fin p.dim) : Polynomial ℝ :=
  specialize (RingHom.id ℝ) (p.chart.right j i)
    (fun k => Option.elim k X (fun _ => 0))

def line (t : ℝ) : M.G :=
  M.law.coord.symm fun i => (linePoly (p := p) j i).eval t

theorem line_coord (t : ℝ) (i : Fin p.dim) :
    M.law.coord (line M j t) i = (linePoly (p := p) j i).eval t := by
  rw [line,Equiv.apply_symm_apply]

theorem line_eq (t : ℝ) : M.law.coord (line M j t) = p.chart.shift j 0 t := by
  funext i
  rw [line_coord,linePoly,eval_specialize]
  have he : (fun k : Option (Fin p.dim) =>
      (Option.elim k (X : Polynomial ℝ) (fun _ => 0)).eval t) = withParameter (0 : Space p.dim) t := by
    funext k
    cases k <;> simp [withParameter]
  rw [he]
  rfl

variable {M}

theorem line_int (h : M.Exact) (n : ℤ) : line M j n = M.gen j ^ n := by
  apply M.law.coord.injective
  rw [line_eq]
  simpa only [one_mul,h.zero] using (h.power 1 j n).symm

theorem line_nat (h : M.Exact) (n : ℕ) : line M j n = M.gen j ^ n := by
  simpa only [Int.cast_natCast,zpow_natCast] using line_int j h (n:ℤ)

theorem line_zero (h : M.Exact) : line M j 0 = 1 := by simpa using line_nat j h 0

theorem line_one (h : M.Exact) : line M j 1 = M.gen j := by simpa using line_nat j h 1

theorem line_degree (h : M.Exact) (i : Fin p.dim) :
    (linePoly (p := p) j i).natDegree ≤ M.law.weight i := by
  suffices hs : ∀ k, ∀ i, M.law.weight i = k →
      (linePoly (p := p) j i).natDegree ≤ k from hs _ i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i hk
    subst k
    let g := linePoly (p := p) j
    let R (x : M.G) := specialize (algebraMap ℚ ℝ) (M.law.mulPoly i)
      (Sum.elim g (C ∘ M.law.coord x))
    have hr (n : ℕ) (x : M.G) :
        (R x).eval (n:ℝ) = M.law.coord (M.gen j ^ n * x) i := by
      rw [M.law.mulLaw,← line_nat j h n]
      unfold R
      rw [eval_specialize]
      congr 1
      funext u
      cases u <;> simp [g,line_coord]
    have hdeg : (R (M.gen j) - R 1).natDegree < M.law.weight i :=
      mixed_degree M.law.positive (M.law.positive i) _ (M.law.mulDegree i)
        g (fun l hl => ih (M.law.weight l) hl l rfl) _ _
    apply difference_degree hdeg
    intro n
    rw [eval_sub,hr,hr,mul_one,← pow_succ,← line_nat j h (n+1),← line_nat j h n,
      line_coord,line_coord,Nat.cast_add,Nat.cast_one]

theorem line_add (h : M.Exact) (x y : ℝ) : line M j (x+y) = line M j x * line M j y := by
  let g := linePoly (p := p) j
  let W (t : ℝ) (i : Fin p.dim) := C (M.law.coord (line M j t) i)
  let R (i : Fin p.dim) (a b : Fin p.dim → Polynomial ℝ) :=
    specialize (algebraMap ℚ ℝ) (M.law.mulPoly i) (Sum.elim a b)
  have hL (x t : ℝ) (i) : (R i (W x) g).eval t = M.law.coord (line M j x * line M j t) i := by
    rw [M.law.mulLaw]
    unfold R
    rw [eval_specialize]
    congr 1
    funext u
    cases u <;> simp [W,g,line_coord]
  have hR (y t : ℝ) (i) : (R i g (W y)).eval t = M.law.coord (line M j t * line M j y) i := by
    rw [M.law.mulLaw]
    unfold R
    rw [eval_specialize]
    congr 1
    funext u
    cases u <;> simp [W,g,line_coord]
  have hl (n : ℕ) (i) : (g i).comp (C (n:ℝ)+X) = R i (W n) g := by
    apply on_naturals
    intro m
    rw [eval_comp,eval_add,eval_C,eval_X,hL,line_nat j h n,line_nat j h m,← pow_add,
      ← line_nat j h (n+m),line_coord,Nat.cast_add]
  have hr (i) : (g i).comp (X+C y) = R i g (W y) := by
    apply on_naturals
    intro n
    rw [eval_comp,eval_add,eval_X,eval_C,hR,← hL,← hl,eval_comp,eval_add,eval_C,eval_X]
  apply M.law.coord.injective
  funext i
  simpa only [eval_comp,eval_add,eval_X,eval_C,hR,line_coord,g] using
    congrArg (eval x) (hr i)

end SarnakK.PrimeTransfer.PowerPath
