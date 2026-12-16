module

public import SarnakK.PrefixBridgeFrame
public import SarnakK.PrefixBridgeBalance

/-!
# Choosing the window geometry for every prefix path

Only the norm of the composite ideal needs to be comparable to the
tuple scale. Correct the generator by a unit, fix the inner size
for every tuple and choose the upper dyadic side after the top
prime scale has been selected.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    {P : Labels J I → Ideal (𝓞 K)} {m : A → Ideal (𝓞 K)} (F : PrefixFrame P m)

def PrefixFrame.rotate (η : PrefixPath A I → (𝓞 K)ˣ) : PrefixFrame P m :=
  { F with
    d := fun u => (η u : 𝓞 K) * F.d u
    factor := fun u => (Ideal.span_singleton_mul_left_unit (η u).isUnit (F.d u)).trans (F.factor u)
    minimum := fun u => by
      rw [Ideal.span_singleton_mul_left_unit (η u).isUnit]
      exact F.minimum u }

omit [DecidableEq S] [∀ s, DecidableEq (J s)] [∀ s j, Fintype (I s j)]
    [∀ s j, DecidableEq (I s j)] in
theorem PrefixFrame.rotated_ideal (η : PrefixPath A I → (𝓞 K)ˣ) (u : PrefixPath A I) :
    Ideal.span {(F.rotate η).d u} = Ideal.span {F.d u} :=
  Ideal.span_singleton_mul_left_unit (η u).isUnit (F.d u)

omit [DecidableEq S] [∀ s, DecidableEq (J s)] [∀ s j, Fintype (I s j)]
    [∀ s j, DecidableEq (I s j)] in
theorem PrefixFrame.dimensions (e : Coordinates K) {C B : ℝ} (hc : 1 ≤ C) (hb : 1 ≤ B)
    (hunit : ∀ x : 𝓞 K, x ≠ 0 → ∃ η : (𝓞 K)ˣ,
      (3 * ‖timeMul e ((η : 𝓞 K) * x)‖)^dK ≤ C * Ideal.absNorm (Ideal.span {x}))
    (hshape : ∀ u, (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ B * F.scale (prefixTuple u))
    (H : (∀ s, J s) → ℝ) (hs : ∀ j, 1 ≤ F.scale j) (hh : ∀ j, F.scale j ≤ H j) :
    ∃ (η : PrefixPath A I → (𝓞 K)ˣ) (k : (∀ s, J s) → ℕ),
      (∀ j, 0 < k j) ∧ (∀ u, 3 * ‖timeMul e ((F.rotate η).d u)‖ ≤ k (prefixTuple u)) ∧
      (∀ j, F.scale j ≤ (k j : ℝ)^dK) ∧
      (∀ j, (k j : ℝ)^dK ≤ (2^dK*(C*B)) * F.scale j) ∧
      ∀ N : ℕ, 0 < N → ∃ n : (∀ s, J s) → ℕ, ∀ j,
        (k j : ℝ)*N ≤ 2*(C*B)*((2^(n j) : ℕ) : ℝ) ∧
        (N : ℝ)^dK * H j ≤ ((2^(n j) : ℕ) : ℝ)^dK ∧
        ((2^(n j) : ℕ) : ℝ)^dK ≤ 2^dK * ((N : ℝ)^dK * H j) := by
  choose η hη using fun u => hunit (F.d u) (F.nonzero u)
  refine ⟨η,prefix_window_sizes Module.finrank_pos prefixTuple
    (fun u => ‖timeMul e ((F.rotate η).d u)‖) (fun _ => norm_nonneg _) F.scale H
    (one_le_mul_of_one_le_of_one_le hc hb) hs hh ?_⟩
  intro u
  rw [mul_assoc C B]
  exact (hη u).trans (mul_le_mul_of_nonneg_left (hshape u) (zero_le_one.trans hc))

end SarnakK.OrdinaryLaw
