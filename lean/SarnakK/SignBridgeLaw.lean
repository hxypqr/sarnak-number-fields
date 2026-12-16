module

public import SarnakK.VonNeumann

/-!
# Finite sampling laws and products of difference steps

Each law is realized on a finite nonempty uniform space. Independent
products can use different support sizes. A direction consists of
the difference of two independent draws from the same law.
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

structure Law (α : Type) where
  Index : Type
  finite : Fintype Index
  inhabited : Nonempty Index
  atIndex : Index → α

attribute [instance] Law.finite Law.inhabited

variable {α β γ E : Type}

def uniform (α : Type) [Fintype α] [Nonempty α] : Law α :=
  ⟨α,inferInstance,inferInstance,id⟩

def point (a : α) : Law α := ⟨Unit,inferInstance,inferInstance,fun _ => a⟩

def Law.pair (μ : Law α) (ν : Law β) (f : α → β → γ) : Law γ :=
  ⟨μ.Index × ν.Index,inferInstance,inferInstance,fun i => f (μ.atIndex i.1) (ν.atIndex i.2)⟩

section Average
variable [AddCommMonoid E] [Module ℚ≥0 E]

def Law.avg (μ : Law α) (f : α → E) := 𝔼 i, f (μ.atIndex i)

theorem Law.congr (μ : Law α) {f g : α → E} (h : ∀ i, f i = g i) : μ.avg f = μ.avg g :=
  congrArg μ.avg (funext h)

theorem Law.const (μ : Law α) (c : E) : μ.avg (fun _ => c) = c := Fintype.expect_const _

theorem Law.swap (μ : Law α) (ν : Law β) (f : α → β → E) :
    μ.avg (fun i => ν.avg (f i)) = ν.avg (fun j => μ.avg fun i => f i j) :=
  Finset.expect_comm _ _ _

theorem Law.pair_avg (μ : Law α) (ν : Law β) (f : α → β → γ) (g : γ → E) :
    (μ.pair ν f).avg g = μ.avg fun i => ν.avg fun j => g (f i j) := by
  change (𝔼 i : μ.Index × ν.Index, g (f (μ.atIndex i.1) (ν.atIndex i.2))) = _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  rfl

theorem point_avg (a : α) (f : α → E) : (point a).avg f = f a := Fintype.expect_const _

theorem uniform_avg [Fintype α] [Nonempty α] (f : α → E) : (uniform α).avg f = 𝔼 x, f x := rfl

end Average

theorem Law.mono (μ : Law α) {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : μ.avg f ≤ μ.avg g :=
  Finset.expect_le_expect fun _ _ => h _

theorem Law.sq (μ : Law α) (f : α → ℝ) : (μ.avg f)^2 ≤ μ.avg fun i => (f i)^2 := by
  simpa only [mul_one,one_pow,Fintype.expect_const,avg] using
    (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun i => f (μ.atIndex i)) (fun _ => 1))

theorem Law.power (μ : Law α) (f : α → ℝ) (n : ℕ) :
    (μ.avg f)^(2^n) ≤ μ.avg fun i => (f i)^(2^n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' (2:ℕ) n,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (μ.sq f) _).trans (ih (fun i => (f i)^2))

theorem Law.square_norm (μ : Law α) (f : α → ℂ) :
    ‖μ.avg f‖^2 = μ.avg fun i => μ.avg fun j => (f i * conj (f j)).re := by
  have he : conj (μ.avg f) = μ.avg fun i => conj (f i) := by
    simp only [avg,Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  calc
    _ = (μ.avg f * conj (μ.avg f)).re := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    _ = _ := by
      rw [he]
      simp only [avg,Finset.expect_mul,Finset.mul_expect,Complex.re_expect]
      rw [Finset.expect_comm]

variable {G : Type} [AddCommGroup G]

def diff (μ : Law G) : Law G := μ.pair μ (· - ·)

def steps : List (Law G) → Law (List G)
  | [] => point []
  | μ :: L => (diff μ).pair (steps L) List.cons

theorem steps_nil [AddCommMonoid E] [Module ℚ≥0 E] (f : List G → E) :
    (steps []).avg f = f [] := point_avg _ _

theorem steps_cons [AddCommMonoid E] [Module ℚ≥0 E]
    (μ : Law G) (L : List (Law G)) (f : List G → E) :
    (steps (μ::L)).avg f = (diff μ).avg fun h => (steps L).avg fun t => f (h::t) :=
  Law.pair_avg _ _ _ _

theorem uniform_shift [Fintype G] [AddCommMonoid E] [Module ℚ≥0 E] (f : G → E) (y : G) :
    (uniform G).avg (fun x => f (x+y)) = (uniform G).avg f :=
  Fintype.expect_equiv (Equiv.addRight y) _ _ (fun _ => rfl)

theorem diff_uniform [Fintype G] [AddCommMonoid E] [Module ℚ≥0 E] (f : G → E) :
    (diff (uniform G)).avg f = (uniform G).avg f := by
  rw [diff,Law.pair_avg,Law.swap]
  simp only [sub_eq_add_neg,uniform_shift,Law.const]

end SarnakK.DifferenceLaw
