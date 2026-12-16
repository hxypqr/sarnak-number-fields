module

public import SarnakK.PlaneKSandersSample

/-!
# Many good samples and their common translates
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}

theorem below_twice [Nonempty X] {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hr : 0 < r)
    (h : (𝔼 x, f x) ≤ r) :
    (Fintype.card X:ℝ) ≤ 2 * (Finset.univ.filter (fun x => f x ≤ 2*r)).card := by
  have hi (x : X) : 2*r ≤ f x + 2*r*(if f x ≤ 2*r then (1:ℝ) else 0) := by
    split
    · simpa using hf x
    · linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hi x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_boole,← Fintype.card_mul_expect] at hs
  apply le_of_mul_le_mul_left _ hr
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]

variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

theorem many_good [Nonempty A] {F : A → G → ℝ}
    (hf : ∀ x y, F x y ∈ Set.Icc (0:ℝ) 1)
    (hk : (Fintype.card G:ℝ) ≤ 2^k * A.card) (ht : |t| ≤ 1) (n : ℕ) :
    ∃ B : Finset (Fin n → G), (Fintype.card (Fin n → G):ℝ) ≤ 2^(k*n+1)*B.card ∧
      ∀ b ∈ B, ∃ a : Fin n → A, (∀ i, b i = (a i).val) ∧
        sampleCost t F a ≤ 4*exp (n*t^2) := by
  let S := Finset.univ.filter (fun a : Fin n → A => sampleCost t F a ≤ 2*(2*exp (n*t^2)))
  let ι (a : Fin n → A) (i : Fin n) := (a i).val
  have hi : Function.Injective ι := fun _ _ he => funext fun i => Subtype.ext (congrFun he i)
  have hs : (Fintype.card (Fin n → A):ℝ) ≤ 2*S.card :=
    below_twice (fun _ => Finset.expect_nonneg fun _ _ => (exp_pos _).le)
      (by positivity) (sample_bound hf ht n)
  refine ⟨S.image ι,?_,fun b hb => ?_⟩
  · rw [Finset.card_image_of_injective _ hi,pow_succ,pow_mul,mul_assoc]
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow] at hs
    exact (pow_le_pow_left₀ (by positivity) hk n).trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs (by positivity))
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨a,fun i => rfl,by linarith [(Finset.mem_filter.mp ha).2]⟩

theorem common_translates [Nonempty X] [AddCommGroup X] (d : G → X)
    {B : Finset X} (hb : (Fintype.card X:ℝ) ≤ 2^k * B.card) :
    ∃ x : X, ∃ T : Finset G, (Fintype.card G:ℝ) ≤ 2^k * T.card ∧ ∀ t ∈ T, x+d t ∈ B := by
  let T (x : X) := Finset.univ.filter fun t => x + d t ∈ B
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun y => (T y).card)
    Finset.univ_nonempty
  refine ⟨x,T x,?_,fun _ ht => (Finset.mem_filter.mp ht).2⟩
  have he (t : G) : (∑ y : X, if y + d t ∈ B then (1:ℝ) else 0) = B.card := by
    exact (Equiv.sum_comp (Equiv.addRight (d t)) (fun y => if y ∈ B then (1:ℝ) else 0)).trans (by simp)
  have hw (y : X) : (∑ t : G, if y + d t ∈ B then (1:ℝ) else 0) ≤ (T x).card := by
    rw [Finset.sum_boole]
    exact_mod_cast hx y (Finset.mem_univ _)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun y _ => hw y
  rw [Finset.sum_comm] at hh
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card X by positivity)
  calc
    _ ≤ (Fintype.card G:ℝ) * (2^k * B.card) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2^k * ((Fintype.card G:ℝ)*B.card) := by ring
    _ ≤ 2^k * ((Fintype.card X:ℝ)*(T x).card) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
