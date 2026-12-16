module

public import SarnakK.RealizeKQuasiFour

/-!
# Short periods forced by translated Fourier bias

If every one of a long sequence of consecutive character powers gives
a large coefficient of the same bounded function, Parseval makes two
powers coincide. This avoids any hypothesis on the exponent of the
ambient finite group.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice

variable {G : Type} [AddCommGroup G] [Fintype G] {M : ℕ} {f : G → ℂ}
  {χ ψ : AddChar G ℂ} {δ : ℝ}

theorem short_order (hf : ∀ x, ‖f x‖ ≤ 1) (hm : 1 < (M:ℝ)*δ^2)
    (hh : ∀ j : ℕ, j < M → δ ≤ ‖coefficient f (j • χ)‖) (hd : 0 ≤ δ) :
    ∃ j : ℕ, 0 < j ∧ j ≤ M ∧ j • χ = 0 := by
  let I := Finset.range M
  let φ (n : ℕ) := n • χ
  have hn : ¬ Set.InjOn φ I := by
    intro hi
    apply hm.not_ge
    calc
      _ = ∑ _ ∈ I.image φ, δ^2 := by
        rw [Finset.sum_const,Finset.card_image_of_injOn hi,nsmul_eq_mul,Finset.card_range]
      _ ≤ ∑ a ∈ I.image φ, ‖coefficient f a‖^2 := by
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
        exact pow_le_pow_left₀ hd (hh _ (Finset.mem_range.mp hj)) _
      _ ≤ ∑ a : AddChar G ℂ, ‖coefficient f a‖^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ = 𝔼 x, ‖f x‖^2 := parseval f
      _ ≤ 1 := Finset.expect_le Finset.univ_nonempty fun x _ => (pow_le_one₀ (norm_nonneg _) (hf x))
  have hp (a b : ℕ) (he : φ a = φ b) (hlt : a < b) (hb : b ∈ I) :
      ∃ j : ℕ, 0 < j ∧ j ≤ M ∧ j • χ = 0 := by
    refine ⟨b-a,by omega,by have := Finset.mem_range.mp hb; omega,?_⟩
    apply add_right_cancel (b := a • χ)
    rw [← add_smul,Nat.sub_add_cancel hlt.le,zero_add]
    exact he.symm
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,he,hne⟩ := hn
  rcases lt_or_gt_of_ne hne with h|h
  · exact hp a b he h hb
  exact hp b a he.symm h ha

theorem phase_pow (v : ℝ) (m : ℕ) : Torus.phase (m*v) = Torus.phase v ^ m := by
  simpa [mul_comm] using phase_zpow v (m:ℤ)

omit [Fintype G] in
theorem order_eval {n : ℕ} (h : n • χ = 0) (x : G) : χ x ^ n = 1 := by
  have he := congrArg (fun a : AddChar G ℂ => a x) h
  simpa only [AddChar.nsmul_apply,AddChar.zero_apply] using he

omit [Fintype G] in
theorem alternating_zero {t u : G} {v : ℝ}
    (hv : (M:ℝ)^2*|v| ≤ 1/2)
    (ht : ∃ j : ℕ, 0 < j ∧ j ≤ M ∧ j • χ = 0)
    (hu : ∃ j : ℕ, 0 < j ∧ j ≤ M ∧ j • ψ = 0)
    (he : Torus.phase v = χ u * conj (ψ t)) : v = 0 := by
  obtain ⟨a,ha,ha',ha₀⟩ := ht
  obtain ⟨b,hb,hb',hb₀⟩ := hu
  have h : Torus.phase (((a*b:ℕ):ℝ)*v) = Torus.phase 0 := by
    rw [phase_pow,he,mul_pow,pow_mul,order_eval ha₀,one_pow,mul_comm a b,
      pow_mul,← map_pow,order_eval hb₀,map_one,one_pow,one_mul]
    simp [Torus.phase]
  have h' : |((a*b:ℕ):ℝ)*v| ≤ 1/2 := by
    rw [abs_mul,Nat.abs_cast]
    apply le_trans _ hv
    exact mul_le_mul_of_nonneg_right (by rw [sq]; exact_mod_cast Nat.mul_le_mul ha' hb') (abs_nonneg _)
  exact (mul_eq_zero.mp (phase_injective h h' (by norm_num))).resolve_left (by positivity)

end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
