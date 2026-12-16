module

public import SarnakK.HeckeBridgeAnnulus
public import SarnakK.HeckeBridgeBlock
public import SarnakK.HeckeBridgeGrid

/-!
# Sampling aligned annular starts on two independent prime windows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField RecordFit
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def gridStart {L Y : ℝ} (h : ℕ) (y : GridSet K L Y) := (h : 𝓞 K)*y.val

def gridFrozen {L Y : ℝ} (h : ℕ) (y : GridSet K L Y) :=
  (OrdinaryLaw.mass (gridStart h y))⁻¹

def gridCost (K : Type) [Field K] [NumberField K] (C : ℝ) : ℝ :=
  C^2 * (2*C) ^ Module.finrank ℚ K

variable {e : Coordinates K} {L Y C δ : ℝ} {h : ℕ} (G : AnnulusGrid e L Y h C δ)

include G in
theorem AnnulusGrid.block : BlockCover (annulus K L (h*Y))
    (fun y : GridSet K L Y => gridStart h y) (fun v : ↥(cube e h) => v.val) :=
  ⟨G.toGrid.inj,G.cover⟩

include G in
theorem AnnulusGrid.freeze (y : GridSet K L Y) (v : ↥(cube e h)) :
    ‖harmonicWeight (gridStart h) (fun v : ↥(cube e h) => v.val) y v -
      (gridFrozen h y : ℂ)‖ ≤ gridFrozen h y * δ := by
  rw [mul_comm]
  unfold harmonicWeight gridFrozen gridStart normN OrdinaryLaw.mass
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact G.variation y v

variable {P Q : Finset (𝓞 K)} [∀ p, Fintype (𝓞 K ⧸ principalRow P p)]
    [∀ q, Fintype (𝓞 K ⧸ principalRow Q q)]

include G in
theorem AnnulusGrid.sample
    (hP : ∀ p ∈ P, Prime (Ideal.span {p})) (hQ : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑Q)
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    (hh : ∀ p, (h : 𝓞 K) ∉ principalRow P p) (hk : ∀ q, (h : 𝓞 K) ∉ principalRow Q q)
    (hper : (Ideal.absNorm (bandPeriod P Q) : ℝ) ≤ Y) :
    BlockSample (fun y : GridSet K L Y => gridFrozen h y)
      (fun y => (bandStart P (gridStart h y),bandStart Q (gridStart h y)))
      (gridCost K C / (Fintype.card ↥(cube e h) : ℝ)) := by
  obtain ⟨z,N,hN,hN',hbox⟩ := G.box
  have hY := G.large
  have hC := G.scale_pos.trans_le G.scale_upper
  let n := (Fintype.card ↥(cube e h) : ℝ)
  let f (y : GridSet K L Y) := y.val-z
  let W := C * (C/Y^dK) / n
  have hw (y : GridSet K L Y) : 0 ≤ gridFrozen h y := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hW (y : GridSet K L Y) : gridFrozen h y ≤ W := by
    unfold gridFrozen gridStart W
    rw [← G.weight]
    exact div_le_div_of_nonneg_right (mul_le_mul G.scale_upper (G.prob_le y)
      (G.prob_pos y).le hC.le) (Nat.cast_nonneg _)
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (sub_left_injective he)
  have ht (y : GridSet K L Y) : f y ∈ cube e N := by
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (hbox y.property)
    unfold f
    rw [← he,add_sub_cancel_left]
    exact ha
  have ha := aligned_sample e N hP hQ hi hj hd hh hk f hf ht ((h : 𝓞 K)*z)
    (gridFrozen h) (show 0 ≤ W by unfold W n; positivity) hw hW
    (Nat.cast_le.mp (hper.trans hN))
  have he (y : GridSet K L Y) : (h : 𝓞 K)*z + h*f y = gridStart h y := by
    unfold f gridStart
    ring
  simp only [he] at ha
  have hbt : W * (2*N : ℝ)^dK ≤ gridCost K C / n := by
    calc
      _ ≤ W * (2*(C*Y))^dK := by
        have hw' : 0 ≤ W := by unfold W n; positivity
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hN' (by norm_num)) dK) hw'
      _ = _ := by
        unfold W gridCost
        rw [← mul_assoc 2,mul_pow (2*C) Y]
        field_simp
  exact ⟨ha.pos.trans hbt,ha.nonneg,fun t =>
    (ha.density t).trans (div_le_div_of_nonneg_right hbt (Nat.cast_nonneg _))⟩

end SarnakK.PrimeTransfer
