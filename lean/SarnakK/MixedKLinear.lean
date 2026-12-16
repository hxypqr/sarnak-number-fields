module

public import SarnakK.MixedKDerivative

/-!
# Ordered derivatives of scalar phases multiplied by linear forms
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators Classical ContDiff

variable {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ} {M R : ℝ} {n d : ℕ}

variable {g : (ι → ℝ) → ℝ} {L : (ι → ℝ) →L[ℝ] ℝ} {x : ι → ℝ} {B T : ℝ}

theorem axis_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : ι) :
    axisDiff i (fun x => f x + g x) = fun x => axisDiff i f x + axisDiff i g x := by
  funext u
  exact congrArg (fun C : (ι → ℝ) →L[ℝ] ℝ => C (Pi.single i 1))
    ((hf.differentiable (by simp) u).hasFDerivAt.add
      (hg.differentiable (by simp) u).hasFDerivAt).fderiv

theorem ordered_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (α : Fin n → ι) :
    ordered (fun x => f x + g x) n α = fun x => ordered f n α x + ordered g n α x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ordered,ih,axis_add (smooth_ordered hf n _) (smooth_ordered hg n _)]
    rfl

theorem ordered_const_mul (hf : ContDiff ℝ ∞ f) (a : ℝ)
    (n : ℕ) (α : Fin n → ι) :
    ordered (fun x => a*f x) n α = fun x => a*ordered f n α x := by
  simpa only [one_smul,one_pow,mul_one] using ordered_dilate hf a 1 n α

theorem ordered_sum {κ : Type} {p : κ → (ι → ℝ) → ℝ}
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (s : Finset κ) (n : ℕ) (α : Fin n → ι) :
    ordered (fun x => ∑ j ∈ s, p j x) n α = fun x => ∑ j ∈ s, ordered (p j) n α x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ordered,ih]
      funext x
      simp [axisDiff]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [ordered_add (hp i) (ContDiff.sum (fun j _ => hp j)),ih]

theorem axis_mul_linear (hf : ContDiff ℝ ∞ f) (i : ι) :
    axisDiff i (fun x => L x * f x) =
      fun x => L (Pi.single i 1) * f x + L x * axisDiff i f x := by
  funext u
  have h := L.hasFDerivAt.mul (hf.differentiable (by simp) u).hasFDerivAt
  unfold axisDiff
  change (fderiv ℝ ((L : (ι → ℝ) → ℝ) * f) u) _ = _
  rw [h.fderiv]
  simp [mul_comm,add_comm]

theorem ordered_mul_linear (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (hL : ∀ v, |L v| ≤ B*‖v‖) (hx : ‖x‖ ≤ T)
    (h : ∀ β, |ordered f n β x| ≤ M)
    (ht : ∀ γ, T*|ordered f (n+1) γ x| ≤ M) (α : Fin (n+1) → ι) :
    |ordered (fun u => L u * f u) (n+1) α x| ≤ ((n:ℝ)+2)*(B*M) := by
  induction n generalizing f with
  | zero =>
    have h₁ := h Fin.elim0
    have h₂ := ht α
    rw [ordered] at h₁
    rw [ordered,ordered] at h₂
    rw [ordered,ordered,axis_mul_linear hf]
    have h' := hL (Pi.single (α 0) 1)
    rw [Pi.norm_single,norm_one,mul_one] at h'
    conv_rhs => rw [Nat.cast_zero,zero_add,two_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul h' h₁ (abs_nonneg _) hB
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right ((hL x).trans (mul_le_mul_of_nonneg_left hx hB))
      (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ hB
  | succ n ih =>
    obtain ⟨i,β,hβ⟩ := ordered_as_gradient (fun u => L u * f u) (n+1) α
    have hf' := smooth_axisDiff hf i
    rw [hβ,gradientJet,axis_mul_linear hf,ordered_add (contDiff_const.mul hf)
      (L.contDiff.mul hf'),ordered_const_mul hf]
    have h' := hL (Pi.single i 1)
    rw [Pi.norm_single,norm_one,mul_one] at h'
    have h₁ (γ : Fin n → ι) : |ordered (axisDiff i f) n γ x| ≤ M := by
      obtain ⟨δ,hδ⟩ := gradient_as_ordered f i n γ
      change |gradientJet f i n γ x| ≤ M
      rw [hδ]
      exact h δ
    have h₂ (γ : Fin (n+1) → ι) : T * |ordered (axisDiff i f) (n+1) γ x| ≤ M := by
      obtain ⟨δ,hδ⟩ := gradient_as_ordered f i (n+1) γ
      change T * |gradientJet f i (n+1) γ x| ≤ M
      rw [hδ]
      exact ht δ
    have h₃ := ih hf' h₁ h₂ β
    refine (abs_add_le _ _).trans ((add_le_add (b:=B*M) ?_ h₃).trans_eq ?_)
    · rw [abs_mul]
      exact mul_le_mul h' (h β) (abs_nonneg _) hB
    push_cast
    ring

end SarnakK.Flatten
