module

public import SarnakK.FormGrid

/-!
# Bounded integral differences have only a constant term

A common translate and step work for every leading degree. The direction
grid and the required progression lengths depend on the original degree
bound. This permits descending without changing the geometric region.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms
open Polynomial
open scoped BigOperators

variable {R ι : Type} [CommRing R]

def evaluate (D : ℕ → R → ℝ) (d : ℕ) (x : R) : ℝ :=
  ∑ i ∈ Finset.range (d + 1), D i x

theorem evaluate_line (D : ℕ → R → ℝ) (d : ℕ) (hd : ∀ i ≤ d, Integral i (D i))
    (z x : R) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ P.coeff d = D d x ∧
      ∀ n : ℕ, P.eval (n : ℝ) = evaluate D d (z + n • x) := by
  induction d with
  | zero => simpa [evaluate] using line_polynomial (hd 0 le_rfl) z x
  | succ d ih =>
    obtain ⟨P,hP,_,he⟩ := ih (fun i hi => hd i (Nat.le_succ_of_le hi))
    obtain ⟨Q,hQ,hc,he'⟩ := line_polynomial (hd (d+1) le_rfl) z x
    refine ⟨P + Q,natDegree_add_le_of_degree_le (Nat.le_succ_of_le hP) hQ,?_,?_⟩
    · rw [coeff_add, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hP), zero_add, hc]
    · intro n
      rw [eval_add, he, he']
      exact (Finset.sum_range_succ (fun i => D i (z + n • x)) (d+1)).symm

theorem leading_vanishes (D : ℕ → R → ℝ) (d : ℕ) (hd : ∀ i ≤ d, Integral i (D i))
    (z x : R) {H : ℝ} (k : ℕ)
    (hgap : 2 ^ d * H < (k : ℝ) ^ d * (d.factorial : ℝ))
    (h : ∀ n : ℕ, n ≤ d → |evaluate D d (z + n • ((k : R) * x))| ≤ H) :
    D d x = 0 := by
  obtain ⟨P,hP,hc,he⟩ := evaluate_line D d hd z ((k : R) * x)
  have ht := top_bound P hP (H := H) (fun n hn => by rw [he]; exact h n hn)
  rw [hc, homogeneous_of_integral (hd d le_rfl) k x] at ht
  obtain ⟨a,ha⟩ := integral_values (hd d le_rfl) x
  rw [ha] at ht ⊢
  by_contra hne
  have hz : a ≠ 0 := fun h' => hne (by rw [h', Int.cast_zero])
  have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by
    have ha' : 0 < |a| := abs_pos.mpr hz
    exact_mod_cast (show (1 : ℤ) ≤ |a| by omega)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ d),
    abs_of_nonneg (by positivity : 0 ≤ (d.factorial : ℝ))] at ht
  apply (not_le.mpr hgap)
  refine le_trans ?_ ht
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) h1) (Nat.cast_nonneg _)

variable [Fintype ι]

/-- A test for a bounded integral polynomial on the translated
progressions indexed by the small direction grid. -/
def Samples (b : Module.Basis ι ℤ R) (z : R) (d k : ℕ) (H : ℝ) (g : R → ℝ) : Prop :=
  ∀ v : ι → ℕ, (∀ i, v i ≤ d) → ∀ n : ℕ, n ≤ d →
    |g (z + n • ((k : R) * testDirection b v))| ≤ H

theorem positive_parts_zero (D : ℕ → R → ℝ) (d : ℕ) (hd : ∀ i ≤ d, Integral i (D i))
    (b : Module.Basis ι ℤ R) (z : R) {H : ℝ} (k : ℕ)
    (hgap : ∀ i : ℕ, 0 < i → i ≤ d → 2 ^ i * H < (k : ℝ) ^ i * (i.factorial : ℝ))
    (h : Samples b z d k H (evaluate D d)) :
    ∀ i : ℕ, 0 < i → i ≤ d → D i = 0 := by
  induction d with
  | zero => intro i hi hle; omega
  | succ d ih =>
    have ht : D (d+1) = 0 := by
      refine grid_zero (hd _ le_rfl) b ?_
      intro v hv
      exact leading_vanishes D (d+1) hd z (testDirection b v) k
        (hgap _ (Nat.succ_pos _) le_rfl) (h v hv)
    have he : evaluate D (d+1) = evaluate D d := by
      funext x
      unfold evaluate
      rw [Finset.sum_range_succ, ht, Pi.zero_apply, add_zero]
    rw [he] at h
    intro i hi hle
    rcases lt_or_eq_of_le hle with hl | rfl
    · exact ih (fun j hj => hd j (Nat.le_succ_of_le hj))
        (fun j hj hj' => hgap j hj (Nat.le_succ_of_le hj'))
        (fun v hv n hn => h v (fun j => Nat.le_succ_of_le (hv j)) n (Nat.le_succ_of_le hn))
        i hi (Nat.le_of_lt_succ hl)
    · exact ht

end SarnakK.Forms
