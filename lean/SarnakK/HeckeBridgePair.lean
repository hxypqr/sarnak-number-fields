module

public import SarnakK.HeckeBridgeCover

/-!
# Uniform two-window decorrelation at the radius of the lower word
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField RecordFit
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

/-- Only the local names of a test are used, so different blocks can
choose unrelated indices of the same dictionary. -/
def gridMesh (e : Coordinates K) (L Y : ℝ) (h : ℕ) {J : Type}
    (f : J → ↥(cube e h) → ℂ) (X : Test) (δ : ℝ) : Prop :=
  waveMesh f (blockWave (fun y : GridSet K L Y => gridStart h y)
    (fun v : ↥(cube e h) => v.val) X) δ

def ShortBand (e : Coordinates K) (h : ℕ) (P : Finset (𝓞 K)) : Prop :=
  ∀ p : ↥P, (h : 𝓞 K) ∉ principalRow P p ∧
    ∀ x y : ↥(cube e h), Ideal.absNorm (Ideal.span {x.val-y.val}) <
      Ideal.absNorm (principalRow P p)

theorem shortBand_cutoff (e : Coordinates K) :
    ∃ T : ℝ, 0 < T ∧ ∀ h : ℕ, 0 < h → ∀ P : Finset (𝓞 K),
      (∀ p ∈ P, T * (h : ℝ)^dK < Ideal.absNorm (Ideal.span {p})) → ShortBand e h P := by
  obtain ⟨C,hC,hu⟩ := coordinate_norm_cap e
  refine ⟨C+1,by positivity,?_⟩
  intro h hh P hp p
  have hm := hp p.val p.property
  have hb : 0 ≤ (h : ℝ)^dK := by positivity
  constructor
  · apply away_of_small _ (Nat.cast_ne_zero.mpr hh.ne')
    rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank]
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow]
    exact (le_mul_of_one_le_left hb (by linarith : 1 ≤ C+1)).trans_lt hm
  · intro x y
    have ha (i) : |(e (x.val-y.val) i : ℝ)| ≤ (h : ℝ) := by
      simpa only [neg_sub_neg] using neg_cube_diameter e y x i
    apply (Nat.cast_lt (α := ℝ)).mp
    refine (hu h (by positivity) _ ha).trans_lt ?_
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb).trans_lt hm

variable {P Q : Finset (𝓞 K)}
    [∀ p, Fintype (𝓞 K ⧸ principalRow P p)] [∀ q, Fintype (𝓞 K ⧸ principalRow Q q)]
    {e : Coordinates K} {L Y C δ : ℝ} {h : ℕ} {J : Type} [Fintype J] [Nonempty J]

set_option maxHeartbeats 1600000 in
theorem AnnulusGrid.discrepancy (G : AnnulusGrid e L Y h C δ)
    (hp : P.Nonempty) (hq : Q.Nonempty)
    (hP : ∀ p ∈ P, Prime (Ideal.span {p})) (hQ : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑Q)
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    (hh : ShortBand e h P) (hk : ShortBand e h Q)
    (hper : (Ideal.absNorm (bandPeriod P Q) : ℝ) ≤ Y)
    {b ε : ℝ} (hb : 1 ≤ b)
    (hb₁ : (realMass P)⁻¹ ≤ b) (hb₂ : (realMass Q)⁻¹ ≤ b) (hε : 0 < ε)
    (hnet : Real.log (2 * (Fintype.card (J × J) : ℝ)) * b^3 ≤ bandAllowance ε * (h : ℝ)^dK)
    (f : J → ↥(cube e h) → ℂ) (hf : ∀ k j, ‖f k j‖ ≤ 1)
    (X Y' : Test) (hx : ∀ n, ‖X n‖ ≤ 1) (hy : ∀ n, ‖Y' n‖ ≤ 1)
    (hout : ∀ n ∉ annulus K L (h*Y), X n = 0)
    (hX : gridMesh e L Y h f X δ) (hY : gridMesh e L Y h f Y' δ) :
    let F := fun n => X n * conj (Y' n)
    let U := gridCost K C * (ε + 6*δ)
    let S := annulus K L (h*Y)
    twoMarkError S P Q F ≤ U ∧ oneMarkError S P F ≤ U ∧ oneMarkError S Q F ≤ U := by
  have hs := G.sample hP hQ hi hj hd (fun p => (hh p).1) (fun q => (hk q).1) hper
  have hsize : (Fintype.card ↥(cube e h) : ℝ) = (h : ℝ)^dK := by
    rw [Fintype.card_coe,card_cube,Nat.cast_pow]
  rw [← hsize] at hnet
  have ht := G.block.discrepancy (fun _ _ he => Subtype.ext he)
    hp hq hP hQ (fun p => (hh p).2) (fun q => (hk q).2)
    hb hb₁ hb₂ hε G.error G.error hnet _ hs G.freeze f hf X Y' hx hy hout hX hY
  have hn : 0 < (Fintype.card ↥(cube e h) : ℝ) := by
    rw [hsize]
    exact pow_pos (Nat.cast_pos.mpr G.side) _
  have he : gridCost K C / (Fintype.card ↥(cube e h) : ℝ) *
      ((ε + 2*(δ+2*δ)) * (Fintype.card ↥(cube e h) : ℝ)) = gridCost K C * (ε + 6*δ) := by
    field_simp
    ring
  simpa only [he] using ht

end SarnakK.PrimeTransfer
