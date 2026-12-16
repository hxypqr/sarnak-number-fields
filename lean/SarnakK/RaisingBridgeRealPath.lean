module

public import SarnakK.MarkWaveDegree
public import SarnakK.TimeMultiplication

/-!
# Extending integral polynomial trajectories to real coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField MvPolynomial OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {s r : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem term_polynomial (e : Coordinates K) (s : ℕ) (j : (Terms.monomials e s).index) :
    ∃ p : MvPolynomial (Fin dK) ℝ, p.totalDegree ≤ s ∧
      ∀ n : 𝓞 K, ((Terms.monomials e s).value j n : ℝ) = eval (rawTime e n) p := by
  induction s with
  | zero =>
    refine ⟨1,by simp,?_⟩
    simp [Terms.monomials,Terms.powers,Terms.constant]
  | succ s ih =>
    obtain ⟨j,k⟩ := j
    obtain ⟨p,hp,he⟩ := ih j
    rcases k with _|k
    · refine ⟨p,hp.trans (Nat.le_succ _),?_⟩
      simpa only [Terms.monomials,Terms.powers,Terms.product,Terms.affineTerms,mul_one] using he
    refine ⟨p * X k,(totalDegree_mul _ _).trans (by simpa using hp),?_⟩
    intro n
    rw [map_mul,eval_X,← he]
    simp only [Terms.monomials,Terms.powers,Terms.product,Terms.affineTerms,Int.cast_mul,rawTime]
    rfl

theorem spans_polynomial {f : 𝓞 K → ℝ} (hf : (Terms.monomials e s).Spans f) :
    ∃ p : MvPolynomial (Fin dK) ℝ, p.totalDegree ≤ s ∧
      ∀ n : 𝓞 K, f n = eval (rawTime e n) p := by
  choose p hp he using term_polynomial e s
  obtain ⟨a,rfl⟩ := hf
  refine ⟨∑ j, C (a j) * p j,?_,?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]; exact hp _
  intro n
  simp only [Terms.eval,map_sum,map_mul,eval_C,he]

theorem rawTime_spans (e : Coordinates K) (j : Fin dK) :
    (Terms.monomials e 1).Spans (fun n => rawTime e n j) := by
  change (Terms.monomials e 1).Spans (fun n => (e n j : ℝ))
  simpa only [Terms.monomials,Terms.powers,Terms.product,Terms.constant,Terms.affineTerms,
    one_mul] using (Terms.monomials e 1).term_value ((),some j)

theorem polynomial_spans (e : Coordinates K) {p : MvPolynomial (Fin dK) ℝ}
    (hp : p.totalDegree ≤ s) :
    (Terms.monomials e s).Spans (fun n => eval (rawTime e n) p) := by
  conv_rhs => enter [n]; rw [p.as_sum,map_sum]
  apply Terms.Spans.sums
  intro m hm
  simp only [eval_monomial,Finsupp.prod]
  apply Terms.Spans.scalar
  have h := Terms.Spans.products m.support (fun i => (rawTime_spans e i).nat_power (m i))
  simp only [mul_one] at h
  exact h.raise ((le_totalDegree hm).trans hp)

theorem latticeTrajectory_iff {g : 𝓞 K → Space r} :
    LatticeTrajectory e s g ↔
    ∃ p : Fin r → MvPolynomial (Fin dK) ℝ, (∀ j, (p j).totalDegree ≤ s) ∧
      ∀ n, g n = coords p (rawTime e n) := by
  constructor
  · intro h
    choose p hp he using fun j => spans_polynomial (h j)
    exact ⟨p,hp,fun n => funext (fun j => he j n)⟩
  rintro ⟨p,hp,he⟩ j
  simp only [he,coords]
  exact polynomial_spans e (hp j)

end SarnakK.Malcev
