module

public import SarnakK.TerminalMatrix

/-!
# Uniform bounds in a simultaneous archimedean coordinate system

The cost of changing coordinates is paid once, independently of
the number of lifting labels. The exponents count all d embeddings
with their repetitions, including at complex places.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open scoped NumberField BigOperators

variable {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ]
    {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ}

theorem list_arch_bounds (P : List (𝓞 K)) (φ : K →+* ℂ) {r Q : ℝ} (hr : 0 ≤ r)
    (hp : ∀ p ∈ P, r ≤ ‖φ (p : K)‖ ∧ ‖φ (p : K)‖ ≤ Q) :
    r ^ P.length ≤ ‖φ (P.prod : K)‖ ∧ ‖φ (P.prod : K)‖ ≤ Q ^ P.length := by
  induction P with
  | nil => simp
  | cons p t ih =>
    have h := hp p List.mem_cons_self
    obtain ⟨hl,hu⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons, List.length_cons,
      show ((p * t.prod : 𝓞 K) : K) = (p : K) * (t.prod : K) from rfl, map_mul, norm_mul,
      pow_succ', pow_succ']
    exact ⟨mul_le_mul h.1 hl (by positivity) (norm_nonneg _),
      mul_le_mul h.2 hu (norm_nonneg _) ((norm_nonneg _).trans h.2)⟩

theorem arch_scaling (L : (ι → ℝ) →L[ℝ] (κ → ℂ)) (hi : Function.Injective L)
    (σ : κ → Fin d → K →+* ℂ)
    (hs : ∀ a x i, L (applyReal (A a) x) i = (∏ j, σ i j (a : K)) * L x i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : List (𝓞 K)) (r Q : ℝ), 0 < r → 0 ≤ Q →
      (∀ p ∈ P, ∀ φ : K →+* ℂ, r ≤ ‖φ (p : K)‖ ∧ ‖φ (p : K)‖ ≤ Q) →
      ∀ x, ‖applyReal (A P.prod) x‖ ≤ C * (Q ^ P.length) ^ d * ‖x‖ ∧
        ‖x‖ ≤ (C / (r ^ P.length) ^ d) * ‖applyReal (A P.prod) x‖ := by
  obtain ⟨c,_,hc⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  have hb (x : ι → ℝ) : ‖x‖ ≤ (c : ℝ) * ‖L x‖ :=
    ZeroHomClass.bound_of_antilipschitz L.toLinearMap hc x
  refine ⟨(c : ℝ) * ‖L‖,by positivity,?_⟩
  intro P r Q hr hQ hp x
  let y := applyReal (A P.prod) x
  let a := (r ^ P.length) ^ d
  let b := (Q ^ P.length) ^ d
  have ha : 0 < a := by unfold a; positivity
  have hz (i : κ) : a ≤ ‖∏ j, σ i j (P.prod : K)‖ ∧ ‖∏ j, σ i j (P.prod : K)‖ ≤ b := by
    have h (j : Fin d) := list_arch_bounds P (σ i j) hr.le (fun p h => hp p h _)
    rw [norm_prod]
    have hl := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
      (fun _ _ => pow_nonneg hr.le P.length) (fun j _ => (h j).1)
    have hu := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
      (fun j _ => norm_nonneg (σ i j (P.prod : K))) (fun j _ => (h j).2)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hl hu
    exact ⟨hl,hu⟩
  have hb' : 0 ≤ b := by unfold b; positivity
  have hU : ‖L y‖ ≤ b * ‖L x‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    unfold y
    rw [hs, norm_mul]
    exact mul_le_mul (hz i).2 (norm_le_pi_norm _ _) (norm_nonneg _) hb'
  have hD : ‖L x‖ ≤ ‖L y‖ / a := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [le_div_iff₀ ha, mul_comm]
    refine le_trans ?_ (norm_le_pi_norm (L y) i)
    unfold y
    rw [hs, norm_mul]
    exact mul_le_mul_of_nonneg_right (hz i).1 (norm_nonneg _)
  constructor
  · calc
      ‖y‖ ≤ (c : ℝ) * ‖L y‖ := hb y
      _ ≤ (c : ℝ) * (b * (‖L‖ * ‖x‖)) := mul_le_mul_of_nonneg_left
        (hU.trans (mul_le_mul_of_nonneg_left (L.le_opNorm x) hb')) (by positivity)
      _ = _ := change _ = (c : ℝ) * ‖L‖ * b * ‖x‖; ring
  · calc
      ‖x‖ ≤ (c : ℝ) * ‖L x‖ := hb x
      _ ≤ (c : ℝ) * ((‖L‖ * ‖y‖) / a) := mul_le_mul_of_nonneg_left
        (hD.trans (div_le_div_of_nonneg_right (L.le_opNorm y) ha.le)) (by positivity)
      _ = _ := change _ = ((c : ℝ) * ‖L‖ / a) * ‖y‖; ring

end SarnakK.ColourMatrix
