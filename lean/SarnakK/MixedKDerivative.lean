module

public import SarnakK.MixedKWitness

/-!
# Recovering small lower derivatives from the phase and highest derivative

A witness for each mixed partial is supplied by iterated unit differences.
The next derivative controls the distance to that witness along a line segment.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators Classical ContDiff

variable {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ} {M R : ℝ} {n d : ℕ}

def jetStep (ι : Type) [Fintype ι] (d : ℕ) : ℝ :=
  2^d + 1 + (Fintype.card ι : ℝ) * d

def jetCost (ι : Type) [Fintype ι] (d : ℕ) : ℝ := (jetStep ι d)^d

theorem jetStep_one (ι : Type) [Fintype ι] (d : ℕ) : 1 ≤ jetStep ι d :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem jetCost_one (ι : Type) [Fintype ι] (d : ℕ) : 1 ≤ jetCost ι d :=
  one_le_pow₀ (jetStep_one ι d)

theorem ordered_segment {x y : ι → ℝ} (hf : ContDiff ℝ ∞ f)
    (α : Fin n → ι) (hy : ‖y-x‖ ≤ n) (hx : ‖x‖ ≤ (n:ℝ)^2) (hm : 0 ≤ M)
    (h : ∀ β u, ‖u‖ ≤ ((n:ℝ)+1)^2 → |ordered f (n+1) β u| ≤ M) :
    |ordered f n α y - ordered f n α x| ≤ (Fintype.card ι : ℝ) * (M * n) := by
  let g := ordered f n α
  let v := y-x
  have hd := axisDiff_line (smooth_ordered hf n α) x v
  have hb (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      ‖∑ i, axisDiff i g (x + t • v) * v i‖ ≤ (Fintype.card ι : ℝ) * (M * n) := by
    have hu : ‖x+t • v‖ ≤ ((n:ℝ)+1)^2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      have h' := (mul_le_of_le_one_left (norm_nonneg v) ht.2.le).trans hy
      exact (add_le_add hx h').trans (by nlinarith)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    have h₁ := h (Fin.cons i α) _ hu
    rw [ordered_cons] at h₁
    exact mul_le_mul h₁ ((Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm v i).trans hy))
      (abs_nonneg _) hm
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hb
  simpa only [v,one_smul,zero_smul,add_zero,add_sub_cancel,Real.norm_eq_abs] using hh

theorem ordered_control (hf : ContDiff ℝ ∞ f) (hm : 0 ≤ M)
    (h : ∀ x, ‖x‖ ≤ (d:ℝ)^2 → |f x| ≤ M)
    (ht : ∀ α x, ‖x‖ ≤ (d:ℝ)^2 → |ordered f d α x| ≤ M)
    (k : ℕ) (hn : n+k=d) (α : Fin n → ι) (x : ι → ℝ) (hx : ‖x‖ ≤ (n:ℝ)^2) :
    |ordered f n α x| ≤ (jetStep ι d)^k*M := by
  induction k generalizing n x with
  | zero =>
    simp only [Nat.add_zero] at hn
    subst n
    simpa only [pow_zero,one_mul] using ht α _ hx
  | succ k ih =>
    have hn' : n+1 ≤ d := by omega
    have hd : (n:ℝ)+1 ≤ d := by exact_mod_cast hn'
    have hb (y : ι → ℝ) (hy : ‖y-x‖ ≤ n) : |f y| ≤ M := by
      apply h
      have hp := norm_sub_le_norm_sub_add_norm_sub y x 0
      rw [sub_zero,sub_zero] at hp
      exact (hp.trans (add_le_add hy hx)).trans (by nlinarith)
    obtain ⟨y,hy,hw⟩ := ordered_witness hf x n α hb
    have hstep := jetStep_one ι d
    let A := (jetStep ι d)^k*M
    have ha : M ≤ A := le_mul_of_one_le_left hm (one_le_pow₀ hstep)
    have ha' := hm.trans ha
    have hI : ∀ β u, ‖u‖ ≤ ((n:ℝ)+1)^2 → |ordered f (n+1) β u| ≤ A := by
      intro β u hu
      exact ih (n:=n+1) (by omega) β u (by push_cast; exact hu)
    have hs := ordered_segment hf α hy hx ha' hI
    rw [abs_sub_comm] at hs
    have h₁ : 2^n*M ≤ 2^d*A := mul_le_mul
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : n ≤ d)) ha hm
        (by positivity)
    conv_lhs => rw [← sub_add_cancel (ordered f n α x) (ordered f n α y)]
    refine (abs_add_le _ _).trans ((add_le_add hs (hw.trans h₁)).trans ?_)
    rw [pow_succ,mul_right_comm _ (jetStep ι d) M]
    change _ ≤ A * jetStep ι d
    have hn'' : (n:ℝ) ≤ d := by linarith
    have hh := mul_le_mul_of_nonneg_left hn'' (mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) ha')
    unfold jetStep
    linarith

omit [Fintype ι] in
theorem gradient_as_ordered (f : (ι → ℝ) → ℝ) (i : ι) (n : ℕ) (α : Fin n → ι) :
    ∃ β, gradientJet f i n α = ordered f (n+1) β := by
  induction n with
  | zero => exact ⟨fun _ => i,rfl⟩
  | succ n ih =>
    obtain ⟨β,hβ⟩ := ih (Fin.tail α)
    refine ⟨Fin.cons (α 0) β,?_⟩
    rw [ordered_cons,← hβ]
    rfl

omit [Fintype ι] in
theorem ordered_as_gradient (f : (ι → ℝ) → ℝ) (n : ℕ) (β : Fin (n+1) → ι) :
    ∃ i α, ordered f (n+1) β = gradientJet f i n α := by
  induction n with
  | zero => exact ⟨β 0,Fin.elim0,rfl⟩
  | succ n ih =>
    obtain ⟨i,α,hα⟩ := ih (Fin.tail β)
    refine ⟨i,Fin.cons (β 0) α,?_⟩
    rw [ordered,hα,gradientJet,ordered_cons]

theorem gradient_bound (hf : ContDiff ℝ ∞ f) (hm : 0 ≤ M)
    (h : ∀ x, ‖x‖ ≤ ((d:ℝ)+2)^2 → |f x| ≤ M)
    (ht : Level (gradientJet f) (d+1) (((d:ℝ)+2)^2) M) :
    ∀ i n, n ≤ d → ∀ α, |gradientJet f i n α 0| ≤ jetCost ι (d+2) * M := by
  have hb : ∀ x, ‖x‖ ≤ (↑(d+2):ℝ)^2 → |f x| ≤ M := by push_cast; exact h
  have hh : ∀ α x, ‖x‖ ≤ (↑(d+2):ℝ)^2 → |ordered f (d+2) α x| ≤ M := by
    intro β x hx
    obtain ⟨i,α,hα⟩ := ordered_as_gradient f (d+1) β
    rw [hα]
    exact ht i α x (by push_cast at hx; exact hx)
  intro i n hn α
  obtain ⟨β,hβ⟩ := gradient_as_ordered f i n α
  rw [hβ]
  refine (ordered_control hf hm hb hh (d+1-n) (by omega) β 0
    (by rw [norm_zero]; positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (jetStep_one ι (d+2)) (by omega : d+1-n ≤ d+2)) hm

end SarnakK.Flatten
