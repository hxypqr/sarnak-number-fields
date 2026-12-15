module

public import SarnakK.CommonForm
public import SarnakK.RayInterpolation
public import SarnakK.LatticeRays

/-!
# From two disjoint approximate substitutions to one unscaled fit

An integral approximation on the full box is obtained by interpolation
from the sublattice of multiples. Sampling the two scaled comparisons
uses the same argument of the original function at each position.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms
open Polynomial
open scoped NumberField BigOperators

variable {R ι : Type} [CommRing R] [Fintype ι]

def LineDegree (d : ℕ) (g : R → ℝ) : Prop :=
  ∀ z x : R, ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧
    ∀ n : ℕ, P.eval (n : ℝ) = g (z + n • x)

def Fits (b : Module.Basis ι ℤ R) (c : R) (L : ℤ) (d : ℕ) (H : ℝ)
    (g : R → ℝ) (a : R) : Prop :=
  ∃ P : ℕ → R → ℝ, (∀ i ≤ d, Integral i (P i)) ∧
    ∀ x, coordBox b c L (a * x) → |g (a * x) - evaluate P d x| ≤ H

theorem unscale {d r : ℕ} {H : ℝ} {a : R} (hr : 0 < r) (ha : a ∣ (r : R))
    (hH : 0 ≤ H) (b : Module.Basis ι ℤ R) (c : R) {I L : ℤ}
    (hL : I + ((d : ℤ) * r + 1) * r ≤ L)
    {g : R → ℝ} (hg : LineDegree d g) (W : ℕ → R → ℝ)
    (hw : ∀ i ≤ d, Integral i (W i))
    (h : ∀ y, coordBox b c L (a * y) → |g (a * y) - evaluate W d (a * y)| ≤ H) :
    Fits b c I d (rayCost d * H) g 1 := by
  refine ⟨W,hw,?_⟩
  intro x hx
  rw [one_mul] at hx ⊢
  obtain ⟨z,hz⟩ := lattice_rays (d := d) hr ha b hx
  obtain ⟨P,hP,hp⟩ := hg z (x-z)
  obtain ⟨Q,hQ,_,hq⟩ := evaluate_line W d hw z (x-z)
  have hdeg : (P - Q).natDegree ≤ d :=
    natDegree_sub_le _ _ |>.trans (max_le hP hQ)
  have ht : ∀ i : ℕ, i ≤ d → |(P-Q).eval ((i : ℝ) * r)| ≤ H := by
    intro i hi
    obtain ⟨⟨y,hy⟩,hb⟩ := hz i hi
    rw [← Nat.cast_mul, eval_sub, hp, hq, hy]
    rw [hy] at hb
    exact h y (fun j => (hb j).trans hL)
  have he := ray_bound hr hH (P - Q) hdeg ht
  rw [eval_sub, ← Nat.cast_one (R := ℝ), hp, hq, one_smul, show z + (x-z) = x by abel] at he
  exact he

variable {K : Type} [Field K] [NumberField K]

theorem below_pos (A : List (𝓞 K)) (ha : ∀ p ∈ A, Prime (Ideal.span {p})) :
    0 < belowProduct A := by
  induction A with
  | nil => simp [belowProduct]
  | cons p A ih =>
    have hp := (rationalBelow_spec (ha p (by simp))).1.pos
    simpa only [belowProduct, List.map_cons, List.prod_cons] using
      Nat.mul_pos hp (ih (fun q hq => ha q (List.mem_cons_of_mem _ hq)))

/-- The only geometric input for the common progression is containment
in the original box after multiplication by both products. -/
theorem disjoint_fit (b : Module.Basis ι ℤ (𝓞 K)) (c : 𝓞 K)
    {I L : ℤ} {d k : ℕ} {H : ℝ} (hH : 0 ≤ H) {g : 𝓞 K → ℝ} (hg : LineDegree d g)
    (A B : List (𝓞 K))
    (ha : ∀ p ∈ A, Prime (Ideal.span {p})) (hb : ∀ p ∈ B, Prime (Ideal.span {p}))
    (hc : Disjoint (Overlap.labelColours A) (Overlap.labelColours B))
    (hL : I + ((d : ℤ) * belowProduct A + 1) * belowProduct A ≤ L)
    (hgap : ∀ i : ℕ, 0 < i → i ≤ d → 2 ^ i * (2*H) < (k : ℝ) ^ i * (i.factorial : ℝ))
    (z : 𝓞 K)
    (hgrid : ∀ v : ι → ℕ, (∀ i, v i ≤ d) → ∀ n : ℕ, n ≤ d →
      coordBox b c L (A.prod * B.prod * (z + n • ((k : 𝓞 K) * testDirection b v))))
    (hA : Fits b c L d H g A.prod) (hB : Fits b c L d H g B.prod) :
    Fits b c I d (rayCost d * H) g 1 := by
  obtain ⟨P,hP,hp⟩ := hA
  obtain ⟨Q,hQ,hq⟩ := hB
  have he : Samples b z d k (2*H)
      (fun x => evaluate P d (B.prod * x) - evaluate Q d (A.prod * x)) := by
    intro v hv n hn
    let x := z + n • ((k : 𝓞 K) * testDirection b v)
    have h₁ : coordBox b c L (A.prod * (B.prod * x)) := by
      rw [← mul_assoc]
      exact hgrid v hv n hn
    have h₂ : coordBox b c L (B.prod * (A.prod * x)) := by
      rw [mul_left_comm]
      exact h₁
    have h₃ := hq _ h₂
    rw [mul_left_comm B.prod A.prod] at h₃
    have h₄ := hp _ h₁
    rw [abs_sub_comm] at h₄
    exact (abs_sub_le _ _ _).trans ((add_le_add h₄ h₃).trans_eq (two_mul H).symm)
  obtain ⟨W,hw,hW⟩ := reconstruct_disjoint A B ha hb hc P Q hP hQ b z k hgap he
  refine unscale (below_pos A ha) (divides_below_product A ha) hH b c hL hg W hw ?_
  intro y hy
  rw [hW]
  exact hp _ hy

end SarnakK.Forms
