module

public import SarnakK.SpectralTrace
public import SarnakK.PrunedPaths

/-!
# Explicit mass and path thresholds

Take the degree floor d and the bounded part C first. The core mass
depends only on d and C, so the lower bound on the test-set size can
be chosen afterwards. The resulting estimate tolerates deletions.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type} [Fintype V]

/-- Order d⁶ for a fixed majorant constant. -/
def coreMass (C d : ℝ) : ℝ :=
  ((1 / (2 * C)) * d ^ 3 / 2) ^ 2 / ((1 + 2 * C) ^ 2 * 5)

/-- A lower bound on path mass before deletion. -/
def pathFloor (κ σ : ℝ) : ℝ := (κ ^ 2 * σ ^ 4 / 400) ^ 2

theorem coreMass_pos {C d : ℝ} (hc : 0 < C) (hd : 0 < d) : 0 < coreMass C d := by
  unfold coreMass
  positivity

theorem pathFloor_pos {κ σ : ℝ} (hk : 0 < κ) (hs : 0 < σ) : 0 < pathFloor κ σ := by
  unfold pathFloor
  positivity

theorem degree_mass {m C ε d : ℝ}
    (hm : 0 < m) (hV : 0 < (Fintype.card V : ℝ)) (hc : 0 < C) (hε : 2 * ε ≤ d)
    (T E : V → V → ℝ) (hr : ∀ x, d ≤ m * ∑ y, T x y)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2)) :
    1 / (2 * C) * d ≤ m * Fintype.card V := by
  let f : V → ℝ := fun _ => 1
  have hf (x : V) : 0 ≤ f x := zero_le_one
  have h := (dominated_pair hm.le T (fun _ _ => C) E hdom f hf).trans
    (add_le_add (bounded_pair hm.le (fun _ _ => C) (fun _ _ => le_rfl) f hf)
      ((le_abs_self _).trans (hE f)))
  have h1 (x : V) : d ≤ f x * step m T f x := by simpa [step, f] using hr x
  have h2 := (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun x _ => h1 x) hm.le).trans h
  have hv : d ≤ 2 * C * (m * Fintype.card V) := by
    apply vertex_mass_lower (mul_pos hm hV) hε
    rw [show d * (m * (Fintype.card V : ℝ)) = m * (Fintype.card V * d) by ring]
    simpa [f] using h2
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm _ (2 * C)]
  exact hv

theorem core_density {m₀ C d a : ℝ} (hc : 0 < C) (hd : 0 < d)
    (hmass : 1 / (2 * C) * d ≤ m₀)
    (ha : 2 * a ^ 2 ≤ 1 / (2 * C) * d ^ 3) :
    a ^ 2 ≤ m₀ * d ^ 2 ∧
    (1 + 2 * C) ^ 2 * (4 * coreMass C d + coreMass C d) ≤ (m₀ * d ^ 2 - a ^ 2) ^ 2 := by
  have hk := coreMass_pos hc hd
  constructor
  · linarith only [ha, mul_le_mul_of_nonneg_right hmass (sq_nonneg d), sq_nonneg a]
  · refine density_scale (c := 1 / (2 * C)) (b := 1 + 2 * C) (M := 1 + 2 * C)
      (κ := coreMass C d) (h := coreMass C d) hd.le (by positivity) (by positivity) (by positivity)
      le_rfl hmass ha ?_
    apply le_of_eq
    unfold coreMass
    have hp : 0 < 1 + 2 * C := by positivity
    field_simp
    <;> ring

theorem floor_le {κ σ a : ℝ} (ha : a ^ 2 ≤ κ ^ 2 * σ ^ 4 / 200) :
    pathFloor κ σ ≤ (max 0 (κ * ((κ * σ ^ 2 / 100) * σ ^ 2 / 2) - a ^ 2 / 2)) ^ 2 := by
  unfold pathFloor
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  refine le_trans ?_ (le_max_right _ _)
  linarith only [ha]

/-- A single core works for all later subkernels of sufficiently small
edge loss. Its mass threshold is independent of both σ and the cutoff. -/
theorem robust_core {m d a σ C ε : ℝ}
    (hm : 0 < m) (hV : 0 < (Fintype.card V : ℝ)) (hcap : m * Fintype.card V ≤ 1)
    (hd : 0 < d) (hσ : 0 < σ) (hc : 0 < C) (he : 0 ≤ ε) (ha : 0 < a)
    (hed : 2 * ε ≤ d) (hε : 2 * ε ≤ a ^ 2) (hC : 4 * C * ε ≤ a ^ 4)
    (hsmall : 2 * a ^ 2 ≤ 1 / (2 * C) * d ^ 3)
    (hcut : a ^ 2 ≤ coreMass C d ^ 2 * σ ^ 4 / 200)
    (T E : V → V → ℝ) (ht : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, d ≤ m * ∑ y, T x y) (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2)) :
    ∃ A : Finset V, coreMass C d ≤ mass m A ∧
      ∀ T' : V → V → ℝ, (∀ x y, 0 ≤ T' x y) → (∀ x y, T' x y ≤ T x y) →
      16 * (m * ∑ x, m * ∑ y, (T x y - T' x y)) ≤ pathFloor (coreMass C d) σ →
      ∀ S ⊆ A, ∀ S' ⊆ A, σ ≤ mass m S → σ ≤ mass m S' →
      3 / 4 * pathFloor (coreMass C d) σ ≤
        m * ∑ x ∈ S, step m T' (step m T' (two m T' S')) x := by
  have hmass := degree_mass hm hV hc hed T E hr hdom hE
  obtain ⟨hsize, hden⟩ := core_density hc hd hmass hsmall
  have hk := coreMass_pos hc hd
  obtain ⟨A, hA, hpath⟩ := paths_of_majorant hm hV hcap hd.le hk hσ hk.le
    hc.le he ha hε hC T E ht hs hr h1 hdom hE hsize hden
  refine ⟨A, hA, ?_⟩
  intro T' hp hle hl S hS S' hS' hB hB'
  have hfull := (floor_le hcut).trans (hpath S hS S' hS' hB hB')
  linarith only [hfull, hl, four_step_loss hm.le T T' hs hp hle h1 S S']

end SarnakK.RobustSet
