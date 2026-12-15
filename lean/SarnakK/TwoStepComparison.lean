module

public import SarnakK.TwoLabels

/-!
# Comparisons in the two-step group

The horizontal lattice and the subgroup of allowable central
polynomials are separate parameters. A level is stable under products
when the central subgroup contains the constant values of the
alternating form on lattice points. The quantitative estimates use
only the left factors, even when the common horizontal shifts on the
right are large.
-/

@[expose] public section
noncomputable section
namespace SarnakK.TwoStep

variable {X Y V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

def mul (g h : V × ℝ) : V × ℝ := (g.1 + h.1, g.2 + h.2 + B g.1 h.1)

def inverse (g : V × ℝ) : V × ℝ := (-g.1, -g.2)

theorem skew (halt : ∀ v, B v v = 0) (v w : V) : B w v = -B v w := by
  have h := halt (v + w)
  simp only [map_add, LinearMap.add_apply, halt] at h
  linarith

theorem assoc (g h k : V × ℝ) : mul B (mul B g h) k = mul B g (mul B h k) := by
  apply Prod.ext
  · exact add_assoc _ _ _
  · simp only [mul, map_add, LinearMap.add_apply]
    ring

theorem cancel_left (halt : ∀ v, B v v = 0) (g h : V × ℝ) :
    mul B (inverse g) (mul B g h) = h := by
  rw [← assoc]
  apply Prod.ext <;> simp [mul, inverse, halt]

theorem cancel_right (halt : ∀ v, B v v = 0) (g h : V × ℝ) :
    mul B (mul B g h) (inverse h) = g := by
  rw [assoc]
  apply Prod.ext <;> simp [mul, inverse, halt]

theorem conjugate (halt : ∀ v, B v v = 0) (g r : V × ℝ) :
    mul B (mul B g r) (inverse g) = (r.1, r.2 + 2 * B g.1 r.1) := by
  apply Prod.ext
  · change g.1 + r.1 + -g.1 = r.1
    abel
  · simp only [mul, inverse, map_add, map_neg, LinearMap.add_apply, halt, skew B halt g.1 r.1]
    ring

def Compares (g h E R : X → V × ℝ) : Prop :=
  ∀ t, g t = mul B (mul B (E t) (h t)) (R t)

variable {B} {g h k E R E₁ E₂ R₁ R₂ : X → V × ℝ}

/-- Right factors compose in the opposite order to left errors. -/
theorem compose (h₁ : Compares B g h E₁ R₁) (h₂ : Compares B h k E₂ R₂) :
    Compares B g k (fun t => mul B (E₁ t) (E₂ t)) (fun t => mul B (R₂ t) (R₁ t)) := by
  intro t
  rw [h₁ t, h₂ t]
  simp only [assoc]

theorem reverse (halt : ∀ v, B v v = 0) (h₁ : Compares B g h E R) :
    Compares B h g (fun t => inverse (E t)) (fun t => inverse (R t)) := by
  intro t
  rw [h₁ t, assoc B (E t), cancel_left B halt, cancel_right B halt]

theorem substitute (h₁ : Compares B g h E R) (f : Y → X) :
    Compares B (g ∘ f) (h ∘ f) (E ∘ f) (R ∘ f) := fun t => h₁ (f t)

def Level (Z : AddSubgroup V) (D : AddSubgroup (X → ℝ)) (r : X → V × ℝ) : Prop :=
  (∃ c ∈ Z, ∀ t, (r t).1 = c) ∧ (fun t => (r t).2) ∈ D

variable {Z : AddSubgroup V} {D : AddSubgroup (X → ℝ)}

theorem level_product (hB : ∀ u ∈ Z, ∀ v ∈ Z, (fun _ : X => B u v) ∈ D)
    (h₁ : Level Z D R₁) (h₂ : Level Z D R₂) :
    Level Z D (fun t => mul B (R₂ t) (R₁ t)) := by
  obtain ⟨⟨u,hu,he⟩,hd⟩ := h₁
  obtain ⟨⟨v,hv,hf⟩,hd'⟩ := h₂
  refine ⟨⟨v+u,Z.add_mem hv hu,fun t => by simp [mul, hf, he]⟩,?_⟩
  simp only [mul, hf, he]
  exact D.add_mem (D.add_mem hd' hd) (hB v hv u hu)

omit [NormedSpace ℝ V] in
theorem level_inverse (h₁ : Level Z D R) : Level Z D (fun t => inverse (R t)) := by
  obtain ⟨⟨u,hu,he⟩,hd⟩ := h₁
  exact ⟨⟨-u,Z.neg_mem hu,fun t => by simp [inverse, he]⟩,D.neg_mem hd⟩

omit [NormedSpace ℝ V] in
theorem level_substitute {D' : AddSubgroup (Y → ℝ)} (h₁ : Level Z D R)
    (f : Y → X) (hf : ∀ P ∈ D, P ∘ f ∈ D') : Level Z D' (R ∘ f) := by
  obtain ⟨⟨u,hu,he⟩,hd⟩ := h₁
  exact ⟨⟨u,hu,fun t => he (f t)⟩,hf _ hd⟩

/-- The error ratio is a conjugate of the right-factor ratio. -/
theorem error_ratio (halt : ∀ v, B v v = 0) (h₁ : Compares B g h E₁ R₁)
    (h₂ : Compares B g h E₂ R₂) (t : X) :
    mul B (E₂ t) (inverse (E₁ t)) =
      mul B (mul B (g t) (mul B (inverse (R₂ t)) (R₁ t))) (inverse (g t)) := by
  have he : mul B (mul B (E₂ t) (inverse (E₁ t))) (g t) =
      mul B (g t) (mul B (inverse (R₂ t)) (R₁ t)) := by
    calc
      _ = mul B (mul B (E₂ t) (h t)) (R₁ t) := by
        rw [assoc B (E₂ t), h₁ t, assoc B (E₁ t), cancel_left B halt, assoc]
      _ = _ := by
        rw [h₂ t, ← assoc B (mul B (mul B (E₂ t) (h t)) (R₂ t)), cancel_right B halt]
  rw [← he, cancel_right B halt]

def form (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : V) : V →ₗ[ℝ] ℝ where
  toFun x := 2 * B x c
  map_add' x y := by simp [mul_add]
  map_smul' a x := by
    change 2 * B (a • x) c = a * (2 * B x c)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

def right (c : V) (P : X → ℝ) (t : X) : V × ℝ := (c,P t)

variable {c₁ c₂ : V} {P₁ P₂ : X → ℝ}

/-- Both coordinates of the relative error. The skew term uses c₂ first. -/
theorem comparison_difference (halt : ∀ v, B v v = 0)
    (h₁ : Compares B g h E₁ (right c₁ P₁)) (h₂ : Compares B g h E₂ (right c₂ P₂)) (t : X) :
    mul B (E₂ t) (inverse (E₁ t)) =
      (c₁ - c₂, form B (c₁ - c₂) (g t).1 + P₁ t - P₂ t - B c₂ c₁) := by
  rw [error_ratio halt h₁ h₂ t, conjugate B halt]
  have hc : mul B (inverse (right c₂ P₂ t)) (right c₁ P₁ t) =
      (c₁ - c₂, P₁ t - P₂ t - B c₂ c₁) := by
    apply Prod.ext
    · change -c₂ + c₁ = c₁ - c₂
      abel
    · simp only [mul, inverse, right, map_neg, LinearMap.neg_apply]
      ring
  rw [hc]
  apply Prod.ext
  · rfl
  · change P₁ t - P₂ t - B c₂ c₁ + 2 * B (g t).1 (c₁ - c₂) =
      2 * B (g t).1 (c₁ - c₂) + P₁ t - P₂ t - B c₂ c₁
    ring

def Small (S : Set X) (H : ℝ) (E : X → V × ℝ) : Prop :=
  ∀ t ∈ S, ‖(E t).1‖ ≤ H ∧ |(E t).2| ≤ H

variable {S : Set X} {H C : ℝ}

omit [NormedSpace ℝ V] in
theorem small_inverse (he : Small S H E) : Small S H (fun t => inverse (E t)) := by
  intro t ht
  simpa only [inverse, norm_neg, abs_neg] using he t ht

theorem small_product (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hB : ∀ u v, |B u v| ≤ C * ‖u‖ * ‖v‖)
    (he : Small S H E₁) (hf : Small S H E₂) :
    Small S (2 * H + C * H ^ 2) (fun t => mul B (E₁ t) (E₂ t)) := by
  intro t ht
  obtain ⟨hu,hu'⟩ := he t ht
  obtain ⟨hv,hv'⟩ := hf t ht
  have hcross : |B (E₁ t).1 (E₂ t).1| ≤ C * H ^ 2 := by
    rw [sq, ← mul_assoc]
    exact (hB _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hC) hv
      (norm_nonneg _) (mul_nonneg hC hH))
  constructor
  · refine (norm_add_le _ _).trans ((add_le_add hu hv).trans ?_)
    rw [two_mul]
    exact le_add_of_nonneg_right (by positivity)
  · exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans ((add_le_add hu' hv').trans_eq (two_mul H).symm)) hcross)

/-- The large individual shifts cancel in the horizontal difference. -/
theorem shift_difference (halt : ∀ v, B v v = 0)
    (h₁ : Compares B g h E₁ (right c₁ P₁)) (h₂ : Compares B g h E₂ (right c₂ P₂))
    (hne : S.Nonempty) (he : Small S H E₁) (hf : Small S H E₂) :
    ‖c₁ - c₂‖ ≤ 2 * H := by
  obtain ⟨t,ht⟩ := hne
  have hh : (E₂ t).1 + -(E₁ t).1 = c₁ - c₂ :=
    congrArg Prod.fst (comparison_difference halt h₁ h₂ t)
  rw [← hh, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf t ht).1 (by simpa using (he t ht).1))

/-- The obstruction arising from the relative centre is the linear
form v ↦ 2 B(v,c₁-c₂). The family F contains the nonzero forms with
the proven bound on the shift. Exclusion is needed only on S and only
against central functions in D. -/
theorem unmarked_form_zero (halt : ∀ v, B v v = 0)
    (h₁ : Compares B g h E₁ (right c₁ P₁)) (h₂ : Compares B g h E₂ (right c₂ P₂))
    (hne : S.Nonempty) (he : Small S H E₁) (hf : Small S H E₂)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hB : ∀ u v, |B u v| ≤ C * ‖u‖ * ‖v‖)
    (hz₁ : c₁ ∈ Z) (hz₂ : c₂ ∈ Z) (hd₁ : P₁ ∈ D) (hd₂ : P₂ ∈ D)
    (hint : ∀ u ∈ Z, ∀ v ∈ Z, (fun _ : X => B u v) ∈ D)
    (F : Finset (V →ₗ[ℝ] ℝ))
    (hF : ∀ c ∈ Z, ‖c‖ ≤ 2 * H → form B c ≠ 0 → form B c ∈ F)
    (hno : ∀ l ∈ F, ∀ P ∈ D, ¬ ∀ t ∈ S, |l (g t).1 - P t| ≤ 2 * H + C * H ^ 2) :
    form B (c₁ - c₂) = 0 := by
  by_contra hne'
  have hm := hF (c₁ - c₂) (Z.sub_mem hz₁ hz₂) (shift_difference halt h₁ h₂ hne he hf) hne'
  apply hno _ hm ((fun _ : X => B c₂ c₁) - (P₁ - P₂))
    (D.sub_mem (hint c₂ hz₂ c₁ hz₁) (D.sub_mem hd₁ hd₂))
  intro t ht
  have hh := (small_product hH hC hB hf (small_inverse he) t ht).2
  dsimp only at hh
  rw [comparison_difference halt h₁ h₂ t] at hh
  change |form B (c₁ - c₂) (g t).1 - (B c₂ c₁ - (P₁ t - P₂ t))| ≤ 2 * H + C * H ^ 2
  rw [show form B (c₁ - c₂) (g t).1 - (B c₂ c₁ - (P₁ t - P₂ t)) =
    form B (c₁ - c₂) (g t).1 + P₁ t - P₂ t - B c₂ c₁ by ring]
  exact hh

/-- When the obstruction vanishes, its evaluation on c₂ also removes
the constant skew correction. This gives a bound for the entire
central difference, including its constant term. -/
theorem centre_difference_bound (halt : ∀ v, B v v = 0)
    (h₁ : Compares B g h E₁ (right c₁ P₁)) (h₂ : Compares B g h E₂ (right c₂ P₂))
    (he : Small S H E₁) (hf : Small S H E₂)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hB : ∀ u v, |B u v| ≤ C * ‖u‖ * ‖v‖)
    (hzero : form B (c₁ - c₂) = 0) :
    ∀ t ∈ S, |P₁ t - P₂ t| ≤ 2 * H + C * H ^ 2 := by
  have hskew : 2 * B c₂ (c₁ - c₂) = 0 := congrArg (fun f : V →ₗ[ℝ] ℝ => f c₂) hzero
  rw [map_sub, halt, sub_zero] at hskew
  have hb : B c₂ c₁ = 0 := by linarith only [hskew]
  intro t ht
  have hh := (small_product hH hC hB hf (small_inverse he) t ht).2
  dsimp only at hh
  rw [comparison_difference halt h₁ h₂ t, hzero, hb] at hh
  simpa using hh

section Grid
open MvPolynomial
variable {σ : Type}

theorem eval_at_integers (P : MvPolynomial σ ℤ) (z : σ → ℤ) :
    eval₂Hom (Int.castRingHom ℝ) (fun i => (z i : ℝ)) P = (eval z P : ℝ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, hp, hq, map_add, Int.cast_add]
  | mul_X p i hp =>
    rw [map_mul, hp, map_mul, Int.cast_mul]
    simp

/-- Concrete interpolation step. The ball must contain an integral
grid with the required cardinalities and congruence spacing, and the
centre difference must have the displayed integral polynomial model. -/
theorem centre_constant_on_grid [Finite σ] (coords : X → σ → ℝ) (P : MvPolynomial σ ℤ)
    (hpoly : ∀ t, P₁ t - P₂ t = eval₂Hom (Int.castRingHom ℝ) (coords t) P)
    (G : σ → Finset ℤ) (a : σ → ℤ) {m b : ℤ} (hgap : 2 * b < m)
    (hdeg : ∀ i, P.degreeOf i < (G i).card) (ha : ∀ i, a i ∈ G i)
    (hcong : ∀ i, ∀ z ∈ G i, m ∣ z - a i)
    (hgrid : ∀ z : σ → ℤ, (∀ i, z i ∈ G i) → ∃ t ∈ S, ∀ i, coords t i = (z i : ℝ))
    (hbound : ∀ t ∈ S, |P₁ t - P₂ t| ≤ (b : ℝ)) :
    ∃ d : ℤ, ∀ t, P₁ t - P₂ t = (d : ℝ) := by
  have hflat : P = MvPolynomial.C (eval a P) := by
    apply label_constant_on_grid P G a hgap hdeg ha hcong
    intro z hz
    obtain ⟨t,ht,hcoord⟩ := hgrid z hz
    have hh := hbound t ht
    rw [hpoly, funext hcoord, eval_at_integers] at hh
    exact_mod_cast hh
  refine ⟨eval a P, fun t => ?_⟩
  rw [hpoly, hflat]
  simp

end Grid

end SarnakK.TwoStep
