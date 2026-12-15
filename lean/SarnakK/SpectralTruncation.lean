module

public import SarnakK.WeightedSpectrum

/-!
# Orthogonal truncation of a two-step kernel

The discarded columns give a Bessel bound in the weighted inner product.
The split at the threshold includes equality in the retained family.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V I : Type} [Fintype V] [Fintype I]

theorem mode_test (m : ℝ) (u : I → V → ℝ) (c : I → ℝ) (g : V → ℝ) :
    (m * ∑ x, (∑ i, c i * u i x) * g x) = ∑ i, c i * projection m u g i := by
  simp only [projection, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem projection_bessel {m : ℝ} (hm : 0 ≤ m) (u : I → V → ℝ)
    (ho : ∀ i j, (m * ∑ x, u i x * u j x) = if i = j then (1 : ℝ) else 0)
    (f : V → ℝ) : (∑ i, projection m u f i ^ 2) ≤ m * ∑ x, f x ^ 2 := by
  let c := projection m u f
  let p (x : V) := ∑ i, c i * u i x
  have h₁ : (m * ∑ x, p x * f x) = ∑ i, c i ^ 2 := by
    simpa only [c, p, sq] using mode_test m u c f
  have h₂ : (m * ∑ x, p x ^ 2) = ∑ i, c i ^ 2 := by
    simp only [sq, p, mode_test, mode_pairing u ho]
  have h := mul_nonneg hm (Finset.sum_nonneg (s := Finset.univ)
    fun x _ => sq_nonneg (p x - f x))
  simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_add, mul_sub] at h
  change (∑ i, c i ^ 2) ≤ _
  linarith only [h, h₁, h₂]

theorem square_expansion {m : ℝ} (T : V → V → ℝ) (u : I → V → ℝ) (l : I → ℝ)
    (ho : ∀ i j, (m * ∑ x, u i x * u j x) = if i = j then (1 : ℝ) else 0)
    (hT : ∀ x y, T x y = ∑ i, l i * (u i x * u i y)) (x w : V) :
    squareKernel m T x w = ∑ i, l i ^ 2 * (u i x * u i w) := by
  have hx (y : V) : T y x = ∑ i, l i * (u i y * u i x) := hT y x
  unfold squareKernel
  simp only [hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = l i * u i x * step m T (u i) w := by
      simp only [step, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by rw [eigen_equation T u l ho hT]; ring

theorem split_square {m t : ℝ} (T : V → V → ℝ) (u : I → V → ℝ) (l : I → ℝ)
    (hsq : ∀ x w, squareKernel m T x w = ∑ i, l i ^ 2 * (u i x * u i w)) (x w : V) :
    gram (fun (i : ↥(Finset.univ.filter fun i => t ≤ |l i|)) y => l i.val * u i.val y) x w -
      squareKernel m T x w =
      -(∑ i : ↥(Finset.univ.filter fun i => ¬ t ≤ |l i|), l i.val ^ 2 * (u i.val x * u i.val w)) := by
  let F (i : I) := l i ^ 2 * (u i x * u i w)
  have h (i : I) : l i * u i x * (l i * u i w) = F i := by unfold F; ring
  rw [hsq, gram]
  simp only [h]
  rw [Finset.sum_coe_sort (Finset.univ.filter (fun i => t ≤ |l i|)) F,
      Finset.sum_coe_sort (Finset.univ.filter (fun i => ¬ t ≤ |l i|)) (fun i => l i ^ 2 * (u i x * u i w))]
  change (∑ i ∈ Finset.univ.filter (fun i => t ≤ |l i|), F i) - (∑ i, F i) =
    -(∑ i ∈ Finset.univ.filter (fun i => ¬ t ≤ |l i|), F i)
  linarith only [Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => t ≤ |l i|) F]

theorem square_mass {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (T : V → V → ℝ)
    (hsym : ∀ x y, T x y = T y x) (hrow : ∀ x, d ≤ m * ∑ y, T x y) :
    m * Fintype.card V * d ^ 2 ≤ m * ∑ w, m * ∑ x, squareKernel m T x w := by
  let f : V → ℝ := fun _ => 1
  have hone (x : V) : step m T f x = m * ∑ y, T x y := by simp [step, f]
  have htwo (w : V) : (m * ∑ x, squareKernel m T x w) = step m T (step m T f) w := by
    have hi : ind (Finset.univ : Finset V) = f := by funext z; simp [ind, f]
    simpa only [two, hi] using sum_squareKernel m T Finset.univ w
  have had : (∑ w, step m T (step m T f) w) = ∑ w, (step m T f w) ^ 2 := by
    simpa only [f, one_mul, sq] using adjoint m hsym f (step m T f)
  simp only [htwo]
  rw [had]
  simp only [hone]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  have h := Finset.sum_le_sum (s := Finset.univ) fun y _ => pow_le_pow_left₀ hd (hrow y) 2
  simpa using h

theorem weighted_cs (w z : V → ℝ) (hw : ∀ y, 0 ≤ w y) :
    (∑ y, w y * z y) ^ 2 ≤ (∑ y, w y) * (∑ y, w y * z y ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y => Real.sqrt (w y)) (fun y => Real.sqrt (w y) * z y)
  have he (y : V) : Real.sqrt (w y) * (Real.sqrt (w y) * z y) = w y * z y := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt (hw y)]
  have hr (y : V) := Real.sq_sqrt (hw y)
  simpa only [he, mul_pow, hr] using h

theorem spectral_row {m t : ℝ} (hm : 0 ≤ m) (T : V → V → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) (hr : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (u : I → V → ℝ) (l : I → ℝ) (ht : ∀ i, t ^ 2 ≤ l i ^ 2)
    (he : ∀ i x, step m T (u i) x = l i * u i x) (x : V) :
    t ^ 2 * (∑ i, |l i| * u i x ^ 2) ≤ step m T (fun y => ∑ i, |l i| * u i y ^ 2) x := by
  have h (i : I) : (l i * u i x) ^ 2 ≤ m * ∑ y, T x y * u i y ^ 2 := by
    have hcs := weighted_cs (fun y => m * T x y) (u i)
      (fun y => mul_nonneg hm (hT x y))
    simp only [mul_assoc, ← Finset.mul_sum] at hcs
    rw [← he i x, step]
    have hp : 0 ≤ m * ∑ y, T x y * u i y ^ 2 :=
      mul_nonneg hm (Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (sq_nonneg _))
    refine hcs.trans ?_
    simpa only [mul_assoc] using mul_le_of_le_one_left hp (hr x)
  calc
    _ ≤ ∑ i, |l i| * (m * ∑ y, T x y * u i y ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine le_trans ?_ (h i)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (ht i) (sq_nonneg _)
    _ = _ := by
      simp only [step, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring

/-- Test the discarded spectrum on the constant function. A negative sign
on the second copy recovers a lower bound for the retained integral. -/
theorem gram_mass_lower {J : Type} [Fintype J] {m d δ : ℝ}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hcap : m * Fintype.card V ≤ 1)
    (T : V → V → ℝ) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, d ≤ m * ∑ y, T x y)
    (a : J → V → ℝ) (u : I → V → ℝ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ δ)
    (hb : ∀ f : V → ℝ, (∑ i, projection m u f i ^ 2) ≤ m * ∑ x, f x ^ 2)
    (he : ∀ x w, gram a x w - squareKernel m T x w =
      -(∑ i, c i * (u i x * u i w))) :
    m * Fintype.card V * d ^ 2 - δ ≤ m * ∑ w, m * ∑ x, gram a x w := by
  have h := tail_energy hδ u c hc hb (fun _ => 1) (fun _ => -1)
  have hsimp (x w : V) :
      (-(∑ i, c i * (u i x * u i w))) * ((1 : ℝ) * -1) =
        squareKernel m T x w - gram a x w := by
    rw [← he]
    ring
  have hneg : (-1 : ℝ) ^ 2 = 1 := by norm_num
  simp only [hsimp, Finset.sum_sub_distrib, mul_sub, one_pow, hneg,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith only [h, square_mass hm hd T hs hr, mul_le_mul_of_nonneg_left hcap hδ]

omit [Fintype I] in
theorem restrict_orthogonality {m : ℝ} (u : I → V → ℝ)
    (ho : ∀ i j, (m * ∑ x, u i x * u j x) = if i = j then (1 : ℝ) else 0)
    (S : Finset I) (i j : ↥S) :
    (m * ∑ x, u i.val x * u j.val x) = @ite ℝ (i = j) (Classical.propDecidable (i = j)) 1 0 := by
  rw [ho]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, show i.val ≠ j.val from fun e => hij (Subtype.ext e)]

/-- Quantitative path bound for a given spectral cutoff. The only spectral
quantity in the scalar density test is the sum of *squared* retained
eigenvalues. No Bessel, kernel splitting or rectangle bound is assumed. -/
theorem paths_of_truncation {m d t κ σ h : ℝ}
    (hm : 0 < m) (hV : 0 < (Fintype.card V : ℝ)) (hcap : m * Fintype.card V ≤ 1)
    (hd : 0 ≤ d) (hκ : 0 < κ) (hσ : 0 < σ) (hh : 0 ≤ h)
    (T : V → V → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, d ≤ m * ∑ y, T x y)
    (u : I → V → ℝ) (l : I → ℝ)
    (ho : ∀ i j, (m * ∑ x, u i x * u j x) = if i = j then (1 : ℝ) else 0)
    (hex : ∀ x y, T x y = ∑ i, l i * (u i x * u i y))
    (hsmall : t ^ 2 ≤ m * Fintype.card V * d ^ 2)
    (hden : (m * Fintype.card V + ∑ i : ↥(Finset.univ.filter fun i => t ≤ |l i|),
        l i.val ^ 2) ^ 2 * (4 * κ + h) ≤ (m * Fintype.card V * d ^ 2 - t ^ 2) ^ 2) :
    ∃ A : Finset V, κ ≤ mass m A ∧ ∀ S ⊆ A, ∀ S' ⊆ A,
      σ ≤ mass m S → σ ≤ mass m S' →
      (max 0 (h * ((κ * σ ^ 2 / 100) * σ ^ 2 / 2) - t ^ 2 / 2)) ^ 2 ≤
        m * ∑ x ∈ S, step m T (step m T (two m T S')) x := by
  let K := Finset.univ.filter fun i => t ≤ |l i|
  let D := Finset.univ.filter fun i => ¬ t ≤ |l i|
  let a (i : ↥K) (x : V) := l i.val * u i.val x
  let v (i : ↥D) := u i.val
  let c (i : ↥D) := l i.val ^ 2
  have hc (i : ↥D) : 0 ≤ c i ∧ c i ≤ t ^ 2 := by
    have ha : |l i.val| < t := lt_of_not_ge (Finset.mem_filter.mp i.property).2
    exact ⟨sq_nonneg _, by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha.le 2⟩
  have hb := projection_bessel hm.le v (restrict_orthogonality u ho D)
  have he : ∀ x w, gram a x w - squareKernel m T x w =
      -(∑ i, c i * (v i x * v i w)) :=
    split_square (t := t) T u l (square_expansion T u l ho hex)
  have hn (i : ↥K) : (m * ∑ x, u i.val x ^ 2) = 1 := by
    simpa [sq] using ho i.val i.val
  have hmass : (m * ∑ x, diagWeight a x) =
      m * Fintype.card V + ∑ i : ↥K, l i.val ^ 2 :=
    retained_mass m (fun i : ↥K => u i.val) (fun i => l i.val) hn
  have hp : 0 < m * ∑ x, diagWeight a x := by
    rw [hmass]
    exact add_pos_of_pos_of_nonneg (mul_pos hm hV) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hl := gram_mass_lower hm.le hd (sq_nonneg t) hcap T hs hr a v c hc hb he
  refine paths_of_tail a hm.le hcap hκ hσ hh (sq_nonneg t) T hT hs hp ?_ v c hc hb he
  rw [hmass]
  exact hden.trans (pow_le_pow_left₀ (sub_nonneg.mpr hsmall) hl 2)

end SarnakK.RobustSet
