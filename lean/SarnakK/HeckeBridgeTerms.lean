module

public import SarnakK.HeckeBridgeSource

/-!
# Finite families of integer polynomial terms

For coefficient reduction it is enough that each term takes integer
values on the lattice and has polynomial growth on the chosen cube.
Repeated indices are allowed. We never need linear independence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

structure Terms (e : Coordinates K) where
  index : Type
  [finite : Fintype index]
  value : index → 𝓞 K → ℤ
  degree : ℕ
  growth : ∀ h : ℕ, 1 ≤ h → ∀ i x, x ∈ cube e h → ‖(value i x:ℝ)‖ ≤ (h:ℝ)^degree

attribute [instance] Terms.finite

namespace Terms

variable {e : Coordinates K} (P Q : Terms e)

def eval (a : P.index → ℝ) (x : 𝓞 K) := ∑ i, a i*(P.value i x:ℝ)

def Spans (f : 𝓞 K → ℝ) : Prop := ∃ a, f = P.eval a

def Reduced (f : 𝓞 K → ℝ) : Prop := ∃ a, ‖a‖ ≤ 1 ∧ f = P.eval a

def constant (e : Coordinates K) : Terms e where
  index := Unit
  value _ _ := 1
  degree := 0
  growth := by simp

theorem spans_const (e : Coordinates K) (c : ℝ) :
    (constant e).Spans (fun _ => c) := by
  refine ⟨fun _ => c,?_⟩
  funext x
  simp [eval,constant]

def join : Terms e where
  index := P.index ⊕ Q.index
  value := Sum.elim P.value Q.value
  degree := P.degree + Q.degree
  growth := by
    intro h hh i x hx
    have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
    rcases i with i|i
    · exact (P.growth h hh i x hx).trans (pow_le_pow_right₀ hh' (Nat.le_add_right _ _))
    exact (Q.growth h hh i x hx).trans (pow_le_pow_right₀ hh' (Nat.le_add_left _ _))

def product : Terms e where
  index := P.index × Q.index
  value i x := P.value i.1 x * Q.value i.2 x
  degree := P.degree + Q.degree
  growth := by
    intro h hh i x hx
    rw [Int.cast_mul,norm_mul,pow_add]
    exact mul_le_mul (P.growth h hh i.1 x hx) (Q.growth h hh i.2 x hx)
      (norm_nonneg _) (by positivity)

theorem eval_join (a : P.index → ℝ) (b : Q.index → ℝ) (x : 𝓞 K) :
    (P.join Q).eval (Sum.elim a b) x = P.eval a x + Q.eval b x := by
  simp [eval,join,Fintype.sum_sum_type]

variable {P Q} {f g : 𝓞 K → ℝ}

theorem Spans.add (hf : P.Spans f) (hg : Q.Spans g) :
    (P.join Q).Spans (fun x => f x+g x) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  exact ⟨Sum.elim a b,funext fun x => (P.eval_join Q a b x).symm⟩

theorem Spans.mul (hf : P.Spans f) (hg : Q.Spans g) :
    (P.product Q).Spans (fun x => f x*g x) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  refine ⟨fun i => a i.1*b i.2,?_⟩
  funext x
  rw [eval,eval,Finset.sum_mul]
  simp only [eval,product,Int.cast_mul,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Spans.left (hf : P.Spans f) (Q : Terms e) : (P.join Q).Spans f := by
  have hz : Q.Spans (fun _ => 0) := ⟨0,by ext x; simp [eval]⟩
  simpa using hf.add hz

theorem Spans.right (hg : Q.Spans g) (P : Terms e) : (P.join Q).Spans g := by
  have hz : P.Spans (fun _ => 0) := ⟨0,by ext x; simp [eval]⟩
  simpa using hz.add hg

theorem Reduced.spans (hf : P.Reduced f) : P.Spans f := by
  obtain ⟨a,_,h⟩ := hf
  exact ⟨a,h⟩

theorem Reduced.left (hf : P.Reduced f) (Q : Terms e) : (P.join Q).Reduced f := by
  obtain ⟨a,ha,rfl⟩ := hf
  refine ⟨Sum.elim a (0 : Q.index → ℝ),?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    rintro (i|i)
    · exact (norm_le_pi_norm a i).trans ha
    simp
  funext x
  rw [eval_join]
  simp [eval]

theorem Spans.reduce (hf : P.Spans f) :
    ∃ m : 𝓞 K → ℤ, P.Spans (fun x => (m x:ℝ)) ∧ P.Reduced (fun x => f x+(m x:ℝ)) := by
  obtain ⟨a,rfl⟩ := hf
  let m (x : 𝓞 K) := ∑ i, -⌊a i⌋ * P.value i x
  let b (i : P.index) := (-⌊a i⌋:ℤ)
  have hb : (fun x => (m x:ℝ)) = P.eval (fun i => (b i:ℝ)) := by
    funext x
    simp only [m,b,eval,Int.cast_sum,Int.cast_mul]
  refine ⟨m,⟨_,hb⟩,fun i => a i+(b i:ℝ),?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp only [b,Int.cast_neg,← sub_eq_add_neg,Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
  funext x
  rw [show (m x:ℝ) = _ from congrFun hb x]
  simp only [eval,add_mul,Finset.sum_add_distrib]

end Terms
end SarnakK.Malcev
