module

public import SarnakK.SignBridgeReadout

/-!
# Testing removal and Gram control on single atoms

The Gram test is linear after subtracting the original word from
its marked version. Removal is a symmetric bilinear estimate, so
passing to combinations costs the square of the wave budget.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {Ω P T : Finset (𝓞 K)} {A B : 𝓞 K → ℂ} {D : Set (𝓞 K → ℂ)} {a b c ε : ℝ}

omit [NumberField K] in
theorem fits_wave (hA : WaveCost D a A) (h : ∀ X ∈ D, Fits Ω P X) :
    Fits Ω P A := by
  have hr (n) : (A n).im = 0 := by
    induction hA with
    | zero => rfl
    | atom hx => exact (h _ hx).real n
    | scale r _ ih => simp [ih]
    | sub _ _ ih ij => simp [ih,ij]
    | increase _ _ ih => exact ih
  refine ⟨⟨hr,hA.vanishes fun _ hx => (h _ hx).zero,
    fun n hn => hA.vanishes fun _ hx => (h _ hx).outside n hn⟩,?_,?_⟩
  · exact fun p hp n hn => by_contra fun he => hn (hA.vanishes fun _ hx =>
      by_contra fun hz => he ((h _ hx).forward p hp n hz))
  · exact fun p hp n hn => by_contra fun he => hn (hA.vanishes fun _ hx =>
      by_contra fun hz => he ((h _ hx).back p hp n hz))

theorem multiplier_smul (Ω T : Finset (𝓞 K)) (r : ℝ) (x : Space Ω) :
    multiplier Ω T (r • x) = r • multiplier Ω T x := by
  ext n
  change Real.sqrt (markAt T n.val) * (r * x n) = r * (Real.sqrt (markAt T n.val) * x n)
  exact mul_left_comm _ _ _

def markedDifference (Ω T P : Finset (𝓞 K)) : Test →ₗ[ℝ] Space Ω where
  toFun A := multiplier Ω T (project Ω (orderedMass P 1 * A - A))
  map_add' A B := by rw [mul_add,add_sub_add_comm,map_add,map_add]
  map_smul' r A := by
    rw [mul_smul_comm,← smul_sub,map_smul,multiplier_smul,RingHom.id_apply]

def GramAtoms (Ω T P : Finset (𝓞 K)) (D : Set Test) (a c : ℝ)
    (U : Fin 4 → Set (Space Ω)) : Prop :=
  ∃ t b, 0 ≤ b ∧ b * a ≤ c ∧ ∀ X ∈ D, WaveCost (U t) b (markedDifference Ω T P X)

theorem GramAtoms.controlled {U : Fin 4 → Set (Space Ω)}
    (h : GramAtoms Ω T P D a c U) (hA : WaveCost D a A) :
    Controlled Ω T P A c U := by
  obtain ⟨t,b,hb,hc,ht⟩ := h
  exact ⟨t,.increase hc (hA.map _ hb ht)⟩

def defect (Ω T : Finset (𝓞 K)) (A B : Test) : ℝ :=
  inner ℝ (multiplier Ω T (project Ω A)) (multiplier Ω T (project Ω B)) -
    inner ℝ (project Ω A) (project Ω B)

theorem defect_right (Ω T : Finset (𝓞 K)) (A : Test) (hB : WaveCost D b B)
    (hε : 0 ≤ ε) (h : ∀ X ∈ D, |defect Ω T A X| ≤ ε) :
    |defect Ω T A B| ≤ b * ε := by
  refine hB.testing (defect Ω T A) hε (by simp [defect]) ?_ ?_ h
  · intro r X
    simp only [defect,map_smul,multiplier_smul,real_inner_smul_right,mul_sub]
  · intro s t X Y _ _
    simp only [defect,map_sub,inner_sub_right]
    ring

theorem defect_comm (Ω T : Finset (𝓞 K)) (A B : Test) :
    defect Ω T A B = defect Ω T B A := by
  rw [defect,defect,real_inner_comm (multiplier Ω T (project Ω A)),
    real_inner_comm (project Ω A)]

def RemovalAtoms (Ω T : Finset (𝓞 K)) (D : Set Test) (a ε : ℝ) : Prop :=
  ∃ r, 0 ≤ r ∧ a^2 * r ≤ ε ∧ ∀ X ∈ D, ∀ Y ∈ D, |defect Ω T X Y| ≤ r

theorem RemovalAtoms.remove (h : RemovalAtoms Ω T D a ε) (hA : WaveCost D a A)
    (hi : InWindow Ω A) :
    |testCross A (top T * A) - testEnergy A| ≤ ε := by
  obtain ⟨r,hr,he,h⟩ := h
  rw [← hi.norm_weighted T,← hi.norm,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  rw [sq,mul_assoc] at he
  refine (defect_right Ω T A hA (mul_nonneg hA.nonneg hr) ?_).trans he
  intro X hx
  rw [defect_comm]
  exact defect_right Ω T X hA hr (h X hx)

end SarnakK.WeightedDescent.Harmonic
