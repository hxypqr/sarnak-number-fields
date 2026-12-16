module

public import SarnakK.PlaneKProductTable

/-!
# The orbit and observable on a product of filtered tables
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Table.Joint
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r t s D : ℕ} (A : Table r s D) (B : Table t s D)

theorem steps (g : ℤ → A.G) (h : ℤ → B.G) (k : ℕ) :
    (diff (T:=table A B))^[k] (fun n => (g n,h n)) =
      fun n => (((diff (T:=A))^[k] g) n,((diff (T:=B))^[k] h) n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (diff (T:=A)),
      Function.iterate_succ_apply' (diff (T:=B)),ih]
    rfl

theorem adapted {g : ℤ → A.G} {h : ℤ → B.G} (hg : A.Adapted g) (hh : B.Adapted h) :
    (table A B).Adapted (fun n => (g n,h n)) := by
  intro k hk i hi n
  rw [steps]
  change weight A B i < k at hi
  change coord A B _ i = 0
  rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [wt_left] at hi
    rw [coord_left]
    exact hg k hk _ hi n
  rw [wt_right] at hi
  rw [coord_right]
  exact hh k hk _ hi n

theorem norm_left (a : A.G × B.G) :
    ‖A.law.coord a.1‖ ≤ ‖coord A B a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [← coord_left A B a]
  exact norm_le_pi_norm _ _

theorem norm_right (a : A.G × B.G) :
    ‖B.law.coord a.2‖ ≤ ‖coord A B a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [← coord_right A B a]
  exact norm_le_pi_norm _ _

theorem test {F : A.G → ℂ} {J : B.G → ℂ} (hf : A.BoundedTest F) (hj : B.BoundedTest J)
    {E : ℕ} (hd : D ≤ E) (he : 2*D^2 ≤ E) :
    ((table A B).enlarge hd).BoundedTest (fun g => F g.1 * J g.2) := by
  refine ⟨fun a => ?_,fun a b hb => ?_,fun a b => ?_⟩
  · rw [norm_mul]
    refine (mul_le_mul (hf.bound _) (hj.bound _) (norm_nonneg _) (by positivity)).trans ?_
    rw [← sq]
    exact_mod_cast (show D^2 ≤ E by omega)
  · obtain ⟨h₁,h₂⟩ := (integral A B b).mp hb
    exact congrArg₂ (· * ·) (hf.periodic a.1 b.1 h₁) (hj.periodic a.2 b.2 h₂)
  change A.G × B.G at a b
  have h₁ := (hf.lip a.1 b.1).trans (mul_le_mul_of_nonneg_left
    (norm_left A B (a*b⁻¹)) (Nat.cast_nonneg D))
  have h₂ := (hj.lip a.2 b.2).trans (mul_le_mul_of_nonneg_left
    (norm_right A B (a*b⁻¹)) (Nat.cast_nonneg D))
  rw [show F a.1*J a.2-F b.1*J b.2 =
    (F a.1-F b.1)*J a.2 + F b.1*(J a.2-J b.2) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul h₁ (hj.bound _) (norm_nonneg _) (by positivity))
    (mul_le_mul (hf.bound _) h₂ (norm_nonneg _) (by positivity))).trans ?_
  have h' : 2*(D:ℝ)^2 ≤ E := by exact_mod_cast he
  change _ ≤ E * ‖coord A B (a*b⁻¹)‖
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h'
    (norm_nonneg (coord A B (a*b⁻¹))))

end SarnakK.Hecke.CoordinateInverse.Table.Joint
