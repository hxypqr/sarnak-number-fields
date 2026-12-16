module

public import SarnakK.PlaneKSandersControl
public import SarnakK.PlaneKSandersCost

/-!
# Quasipolynomial Bogolyubov lemma

A set of density at least 2⁻ᵏ in any finite abelian group has a
fourfold difference set containing a Bohr neighbourhood of rank
at most 2²⁸ k⁴. Croot–Sisask supplies the approximate translations,
and the large characters of those translations are covered by a
short list using a Riesz product.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Sanders

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Finset G} {k : ℕ}

omit [DecidableEq G] in
theorem positive_of_density (hA : (Fintype.card G:ℝ) ≤ 2^k * A.card) :
    Nonempty A := by
  have h : (0:ℝ) < 2^k * A.card := lt_of_lt_of_le (by positivity) hA
  have ha : 0 < (A.card:ℝ) := pos_of_mul_pos_right h (by positivity)
  exact Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by exact_mod_cast ha))

theorem quasi_bogolyubov (hk : 1 ≤ k) (hA : (Fintype.card G:ℝ) ≤ 2^k*A.card) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 2^28*k^4 ∧
      ∀ x ∈ bohr S (((2:ℝ)^(k+32) * (k:ℝ)^4)⁻¹), x ∈ A+A-(A+A) := by
  let := positive_of_density hA
  obtain ⟨T,hT,ht⟩ := croot_sisask (indic_range (A+A)) hk hA
  let := positive_of_density hT
  obtain ⟨S,hS,hc⟩ := chang hT (show 0 ≤ ((2:ℝ)^(k+32) * (k:ℝ)^4)⁻¹ by positivity)
  have hf := smooth_cost hA (smooth_range (A := A) (indic_range (A+A)))
  refine ⟨S,hS.trans (rank_cost hk),fun x hx => smooth_support ?_⟩
  have h := small_displacement hk ht hc (radius_cost hk) hf hx
  rw [smooth_center] at h
  exact fun he => by rw [he,zero_sub,abs_neg,abs_one] at h; exact lt_irrefl _ h

end SarnakK.Hecke.CoordinateInverse.Derivative
