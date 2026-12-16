module

public import SarnakK.RowSignFrame

/-!
# Uniform polynomial majorants for varying numerical data
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {ι : Type} {D f g : ι → ℝ}

/-- The exponent is chosen before any member of the family. -/
structure PowerBound (D f : ι → ℝ) : Prop where
  base : ∀ i, 2 ≤ D i
  nonneg : ∀ i, 0 ≤ f i
  bound : ∃ n : ℕ, ∀ i, f i ≤ D i ^ n

namespace PowerBound

theorem of_le (hD : ∀ i, 2 ≤ D i) (hf : ∀ i, 0 ≤ f i) {m : ℕ}
    (h : ∀ i, f i ≤ D i ^ m) : PowerBound D f := ⟨hD,hf,m,h⟩

theorem const (hD : ∀ i, 2 ≤ D i) {c : ℝ} (hc : 0 ≤ c) :
    PowerBound D (fun _ => c) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ) < 2)
  exact ⟨hD,fun _ => hc,n,fun i => hn.le.trans (pow_le_pow_left₀ (by norm_num) (hD i) _)⟩

theorem one (hD : ∀ i, 2 ≤ D i) : PowerBound D (fun _ => 1) := const hD zero_le_one

theorem two (hD : ∀ i, 2 ≤ D i) : PowerBound D (fun _ => 2) := const hD (by norm_num)

theorem pos (h : PowerBound D f) (i : ι) : 1 ≤ D i := one_le_two.trans (h.base i)

theorem add (h : PowerBound D f) (k : PowerBound D g) :
    PowerBound D (fun i => f i + g i) := by
  obtain ⟨n,hn⟩ := h.bound
  obtain ⟨m,hm⟩ := k.bound
  refine ⟨h.base,fun i => add_nonneg (h.nonneg i) (k.nonneg i),max n m + 1,?_⟩
  intro i
  have hp := h.pos i
  calc
    _ ≤ D i ^ max n m + D i ^ max n m := add_le_add
      ((hn i).trans (pow_le_pow_right₀ hp (le_max_left _ _)))
      ((hm i).trans (pow_le_pow_right₀ hp (le_max_right _ _)))
    _ ≤ _ := by rw [← two_mul,pow_succ']; gcongr; exact h.base i

theorem mul (h : PowerBound D f) (k : PowerBound D g) :
    PowerBound D (fun i => f i * g i) := by
  obtain ⟨n,hn⟩ := h.bound
  obtain ⟨m,hm⟩ := k.bound
  refine ⟨h.base,fun i => mul_nonneg (h.nonneg i) (k.nonneg i),n+m,?_⟩
  intro i
  rw [pow_add]
  exact mul_le_mul (hn i) (hm i) (k.nonneg i) ((h.nonneg i).trans (hn i))

theorem pow (h : PowerBound D f) (m : ℕ) : PowerBound D (fun i => f i ^ m) := by
  obtain ⟨n,hn⟩ := h.bound
  refine ⟨h.base,fun i => pow_nonneg (h.nonneg i) _,n*m,?_⟩
  intro i
  rw [pow_mul]
  exact pow_le_pow_left₀ (h.nonneg i) (hn i) _

theorem ceil (h : PowerBound D f) : PowerBound D (fun i => (⌈f i⌉₊:ℝ)) := by
  obtain ⟨n,hn⟩ := (h.add (one h.base)).bound
  exact ⟨h.base,fun _ => by positivity,n,fun i =>
    (Nat.ceil_lt_add_one (h.nonneg i)).le.trans (hn i)⟩

theorem raise (h : PowerBound D f) (hD : ∀ i, D i ≤ g i) : PowerBound g f := by
  obtain ⟨n,hn⟩ := h.bound
  exact ⟨fun i => (h.base i).trans (hD i),h.nonneg,n,fun i =>
    (hn i).trans (pow_le_pow_left₀ (zero_le_one.trans (h.pos i)) (hD i) _)⟩

theorem dominates (h : PowerBound D f) : ∃ m : ℕ, 1 ≤ m ∧
    ∀ n : ℕ, m ≤ n → ∀ i, f i ≤ D i^n := by
  obtain ⟨n,hn⟩ := h.bound
  exact ⟨n+1,Nat.succ_pos _,fun m hm i =>
    (hn i).trans (pow_le_pow_right₀ (h.pos i) (Nat.le_of_succ_le hm))⟩

end PowerBound

end SarnakK.SimLift
