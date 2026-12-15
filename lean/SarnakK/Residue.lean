module

public import SarnakK.PairForms
public import SarnakK.VonNeumann

/-!
# The two generalized von Neumann estimates in the residue ring

The first distinguishes the variable of prime replacement. The second
distinguishes one of the remaining shifts. The directions used below only
invert slope differences, so splitting of the rational prime is harmless.
-/

@[expose] public section
noncomputable section
namespace SarnakK

open Filter
open scoped NumberField Classical BigOperators

section Ring
variable {R ι : Type} [CommRing R]

def slopeHom (a : R) : R × R →+ R where
  toFun := slopeForm a
  map_zero' := by change (0 : R) + a * 0 = 0; simp
  map_add' := by
    intro x y
    change x.1 + y.1 + a * (x.2 + y.2) = x.1 + a * x.2 + (y.1 + a * y.2)
    ring

def verticalHom (R : Type) [CommRing R] : R × R →+ R where
  toFun := Prod.snd
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- Displace the second coordinate by `u * t`, keeping the form of slope `a` fixed. -/
def shiftDirection (a u : R) : R →+ R × R where
  toFun t := (-(a * (u * t)), u * t)
  map_zero' := by
    change (-(a * (u * 0)), u * 0) = ((0 : R), (0 : R))
    simp
  map_add' := by
    intro x y
    apply Prod.ext
    · change -(a * (u * (x + y))) = -(a * (u * x)) + -(a * (u * y))
      ring
    · exact mul_add _ _ _

theorem shiftDirection_zero (a u t : R) : slopeHom a (shiftDirection a u t) = 0 := by
  change -(a * (u * t)) + a * (u * t) = 0
  exact neg_add_cancel _

variable [Fintype R]

theorem vertical_von_neumann (s : Finset ι) (hs : s.Nonempty) (a : ι → R)
    (f : R → ℂ) (w : ι → R → ℂ) (hw : ∀ i ∈ s, ∀ x, ‖w i x‖ ≤ 1) :
    ‖𝔼 z : R × R, f z.2 * ∏ i ∈ s, w i (slopeForm (a i) z)‖ ^ (2 ^ s.card) ≤
      gowersPower (s.card - 1) f := by
  refine generalized_von_neumann s hs (verticalHom R) (fun i => slopeHom (a i)) ?_ f w hw
  intro i _
  exact ⟨shiftDirection (a i) 1, fun t => one_mul t, shiftDirection_zero (a i) 1⟩

theorem slope_von_neumann (s : Finset ι) (hs : s.Nonempty) (b : R) (a : ι → R)
    (ha : ∀ i ∈ s, IsUnit (b - a i))
    (f : R → ℂ) (w : ι → R → ℂ) (hw : ∀ i ∈ s, ∀ x, ‖w i x‖ ≤ 1) :
    ‖𝔼 z : R × R, f (slopeForm b z) * ∏ i ∈ s, w i (slopeForm (a i) z)‖ ^ (2 ^ s.card) ≤
      gowersPower (s.card - 1) f := by
  refine generalized_von_neumann s hs (slopeHom b) (fun i => slopeHom (a i)) ?_ f w hw
  intro i hi
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp (ha i hi)
  refine ⟨shiftDirection (a i) u, ?_, shiftDirection_zero (a i) u⟩
  intro t
  change -(a i * (u * t)) + b * (u * t) = t
  calc
    _ = (u * (b - a i)) * t := by ring
    _ = t := by rw [hu, one_mul]

end Ring

variable {K ι : Type} [Field K] [NumberField K]

/-- Both applications hold for the same sufficiently large rational primes,
uniformly in all the functions on the residue ring. -/
theorem eventually_residue_von_neumann (s : Finset ι) (hs : s.Nonempty) (a : ι → 𝓞 K)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ≠ a j) :
    ∀ᶠ q : ℕ in atTop, ∀ hp : q.Prime,
      letI : Fintype (ModRing K q) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
      (∀ (f : ModRing K q → ℂ) (w : ι → ModRing K q → ℂ),
        (∀ i ∈ s, ∀ x, ‖w i x‖ ≤ 1) →
        ‖𝔼 z : ModRing K q × ModRing K q,
          f z.2 * ∏ i ∈ s, w i (slopeForm (reduceMod K q (a i)) z)‖ ^ (2 ^ s.card) ≤
            gowersPower (s.card - 1) f) ∧
      (∀ j ∈ s, (s.erase j).Nonempty →
        ∀ (f : ModRing K q → ℂ) (w : ι → ModRing K q → ℂ),
        (∀ i ∈ s.erase j, ∀ x, ‖w i x‖ ≤ 1) →
        ‖𝔼 z : ModRing K q × ModRing K q, f (slopeForm (reduceMod K q (a j)) z) *
          ∏ i ∈ s.erase j, w i (slopeForm (reduceMod K q (a i)) z)‖ ^ (2 ^ (s.erase j).card) ≤
            gowersPower ((s.erase j).card - 1) f) := by
  filter_upwards [eventually_pair_forms s a ha] with q hq
  intro hp
  let _ : Fintype (ModRing K q) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  refine ⟨vertical_von_neumann s hs (fun i => reduceMod K q (a i)), ?_⟩
  intro j hj hj'
  refine slope_von_neumann (s.erase j) hj' (reduceMod K q (a j)) (fun i => reduceMod K q (a i)) ?_
  intro i hi
  obtain ⟨hij,hi'⟩ := Finset.mem_erase.mp hi
  exact ((hq hp).2 j hj i hi' hij.symm).1

end SarnakK
