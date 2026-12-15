module

public import SarnakK.ColourMatrix

/-!
# Simultaneous lifting at every vertex and in every degree

Each homogeneous degree j has its own coefficient basis I j. The
local comparisons are indexed by a family B depending on the vertex.
The correction is chosen before taking an edge or choosing its two
transported members. Successive rounds can discard edges.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open Matrix
open scoped NumberField

variable {K : Type} [Field K] {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)]

def AtLevel (A : ∀ j, 𝓞 K → Matrix (I j) (I j) ℤ) (M : 𝓞 K)
    (F : ∀ j, I j → ℤ) : Prop :=
  ∀ j, ∃ w, F j = A j M *ᵥ w

def pull (A : ∀ j, 𝓞 K → Matrix (I j) (I j) ℤ) (a : 𝓞 K)
    (F : ∀ j, I j → ℤ) : ∀ j, I j → ℤ :=
  fun j => A j a *ᵥ F j

def adjusted (A : ∀ j, 𝓞 K → Matrix (I j) (I j) ℤ) (p q : 𝓞 K)
    (X Y D : ∀ j, I j → ℤ) : ∀ j, I j → ℤ :=
  D + pull A q X - pull A p Y

variable {A : ∀ j, 𝓞 K → Matrix (I j) (I j) ℤ} {M N : 𝓞 K}
    {F G : ∀ j, I j → ℤ}

theorem level_zero (A : ∀ j, 𝓞 K → Matrix (I j) (I j) ℤ) (M : 𝓞 K) :
    AtLevel A M 0 := by
  intro j
  exact ⟨0, (Matrix.mulVec_zero _).symm⟩

theorem level_add (hF : AtLevel A M F) (hG : AtLevel A M G) : AtLevel A M (F + G) := by
  intro j
  obtain ⟨x, hx⟩ := hF j
  obtain ⟨y, hy⟩ := hG j
  exact ⟨x + y, by rw [Pi.add_apply, hx, hy, mulVec_add]⟩

theorem adjusted_zero (A : ∀ j, 𝓞 K → Matrix (I j) (I j) ℤ) (p q : 𝓞 K)
    (D : ∀ j, I j → ℤ) : adjusted A p q 0 0 D = D := by
  funext j
  simp [adjusted, pull]

theorem adjusted_add (A : ∀ j, 𝓞 K → Matrix (I j) (I j) ℤ) (p q : 𝓞 K)
    (X Y X' Y' D : ∀ j, I j → ℤ) :
    adjusted A p q X' Y' (adjusted A p q X Y D) =
      adjusted A p q (X + X') (Y + Y') D := by
  funext j
  simp only [adjusted, pull, Pi.add_apply, Pi.sub_apply, mulVec_add]
  abel

variable [∀ j, DecidableEq (I j)] {d : J → ℕ} (hA : ∀ j, ColourMatrix (A j) (d j))
include hA

theorem level_restrict (h : M ∣ N) (hF : AtLevel A N F) : AtLevel A M F := by
  obtain ⟨b, rfl⟩ := h
  intro j
  obtain ⟨w, hw⟩ := hF j
  exact ⟨A j b *ᵥ w, by rw [hw, (hA j).mul, mulVec_mulVec]⟩

variable {V E : Type*}

/-- On any interval of rounds a single correction suffices at each
vertex. The edge formula is required only for the edges that survive. -/
theorem accumulate (M : ℕ → 𝓞 K) (hM : ∀ n, M n ∣ M (n + 1))
    (src dst : E → V) (p q : E → 𝓞 K) (kept : ℕ → Set E)
    (hkept : ∀ n, kept (n + 1) ⊆ kept n)
    (D : ℕ → E → ∀ j, I j → ℤ)
    (hstep : ∀ n, ∃ τ : V → ∀ j, I j → ℤ, (∀ x, AtLevel A (M n) (τ x)) ∧
      ∀ e ∈ kept (n + 1),
        D (n + 1) e = adjusted A (p e) (q e) (τ (src e)) (τ (dst e)) (D n e))
    (k n : ℕ) (hkn : k ≤ n) :
    ∃ u : V → ∀ j, I j → ℤ, (∀ x, AtLevel A (M k) (u x)) ∧
      ∀ e ∈ kept n, D n e = adjusted A (p e) (q e) (u (src e)) (u (dst e)) (D k e) := by
  have hdiv (l : ℕ) (hl : k ≤ l) : M k ∣ M l := by
    induction l, hl using Nat.le_induction with
    | base => exact dvd_refl _
    | succ i _ ih => exact dvd_trans ih (hM i)
  induction n, hkn using Nat.le_induction with
  | base =>
    exact ⟨fun _ => 0, fun _ => level_zero A (M k), fun e _ => (adjusted_zero A _ _ (D k e)).symm⟩
  | succ n hn ih =>
    obtain ⟨u, hu, hE⟩ := ih
    obtain ⟨τ, hτ, hn'⟩ := hstep n
    refine ⟨fun x => u x + τ x, fun x =>
      level_add (hu x) (level_restrict hA (hdiv n hn) (hτ x)), ?_⟩
    intro e he
    rw [hn' e he, hE e (hkept n he), adjusted_add]

variable [NumberField K] {P : 𝓞 K}

/-- The empty family is allowed, for example at an isolated vertex. -/
theorem vertex_lift {B : Type*} (M : 𝓞 K) (hP : Prime (Ideal.span {P}))
    (b : B → 𝓞 K) (D : B → ∀ j, I j → ℤ)
    (hb : ∀ i, Prime (Ideal.span {b i})) (hc : ∀ i, rationalBelow (b i) ≠ rationalBelow P)
    (hD : ∀ i, AtLevel A M (D i))
    (hcompat : ∀ i l, AtLevel A (M * P) (pull A (b i) (D l) - pull A (b l) (D i))) :
    ∃ τ : ∀ j, I j → ℤ, AtLevel A M τ ∧
      ∀ i, AtLevel A (M * P) (D i + pull A (b i) τ) := by
  by_cases h : Nonempty B
  · obtain ⟨a⟩ := h
    have hstep (j : J) := (hA j).crt_step M b (fun i => D i j) a (hb a) hP (hc a)
      (fun i => hD i j) (fun i => hcompat a i j)
    choose τ hτ hfix using hstep
    exact ⟨τ, hτ, fun i j => hfix j i⟩
  · exact ⟨0, level_zero A M, fun i => (h ⟨i⟩).elim⟩

/-- Every edge has a compatible pair of members carrying the same
prime. The witnesses may depend on the edge, while the correction
depends only on its vertex. All comparisons use all degrees. -/
theorem graph_lift (M : 𝓞 K) (hP : Prime (Ideal.span {P}))
    (src dst : E → V) (p q : E → 𝓞 K) (F : E → ∀ j, I j → ℤ)
    (B : V → Type*) (b : ∀ x, B x → 𝓞 K) (D : ∀ x, B x → ∀ j, I j → ℤ)
    (hb : ∀ x i, Prime (Ideal.span {b x i}))
    (hc : ∀ x i, rationalBelow (b x i) ≠ rationalBelow P)
    (hD : ∀ x i, AtLevel A M (D x i)) (hF : ∀ e, AtLevel A M (F e))
    (hcompat : ∀ x i l, AtLevel A (M * P)
      (pull A (b x i) (D x l) - pull A (b x l) (D x i)))
    (htransport : ∀ e, ∃ i : B (src e), ∃ l : B (dst e), b (src e) i = b (dst e) l ∧
      AtLevel A (M * P) (pull A (b (src e) i) (F e) - pull A (q e) (D (src e) i) +
        pull A (p e) (D (dst e) l))) :
    ∃ τ : V → ∀ j, I j → ℤ, (∀ x, AtLevel A M (τ x)) ∧
      (∀ x i, AtLevel A (M * P) (D x i + pull A (b x i) (τ x))) ∧
      ∀ e, AtLevel A (M * P) (adjusted A (p e) (q e) (τ (src e)) (τ (dst e)) (F e)) := by
  choose τ hτ hfix using fun x =>
    vertex_lift hA M hP (b x) (D x) (hb x) (hc x) (hD x) (hcompat x)
  refine ⟨τ, hτ, hfix, ?_⟩
  intro e
  obtain ⟨i, l, heq, hlink⟩ := htransport e
  have hdst := hfix (dst e) l
  rw [← heq] at hdst
  intro j
  exact (hA j).edge_level M (p e) (q e) (hb _ i) hP (hc _ i) (F e j)
    (D (src e) i j) (D (dst e) l j) (τ (src e) j) (τ (dst e) j)
    (hF e j) (hτ _ j) (hτ _ j) (hfix _ i j) (hdst j) (hlink j)

end SarnakK.ColourMatrix
