module

public import SarnakK.SignBridgePatch
public import SarnakK.SignBridgeBroadcast

/-!
# Compensating the harmonic density at the start

Keep the whole grid cells meeting the truncation. Multiplying the
test by a factor between 1−2δ and 1 makes the harmonic coefficient
constant on each cell after the uniform-to-harmonic conversion.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {L Y C δ : ℝ} {H : ℕ}

def cells (e : Coordinates K) (L Y : ℝ) (H : ℕ) : Finset (𝓞 K) :=
  Finset.univ.image fun i : GridSet K L Y × ↥(cube e H) => (H : 𝓞 K)*i.1.val+i.2.val

theorem cell_at (y : GridSet K L Y) (v : ↥(cube e H)) :
    (H : 𝓞 K)*y.val+v.val ∈ cells e L Y H :=
  Finset.mem_image.mpr ⟨(y,v),Finset.mem_univ _,rfl⟩

theorem cell_cover (G : AnnulusGrid e L Y H C δ) :
    annulus K L (H*Y) ⊆ cells e L Y H := by
  intro n hn
  obtain ⟨y,v,rfl⟩ := G.cover _ hn
  exact cell_at y v

theorem cells_inside {V : Finset (𝓞 K)}
    (hs : ∀ y : GridSet K L Y, ∀ v : ↥(cube e H), (H : 𝓞 K)*y.val+v.val ∈ V) :
    cells e L Y H ⊆ V := by
  intro n hn
  obtain ⟨⟨y,v⟩,_,rfl⟩ := Finset.mem_image.mp hn
  exact hs y v

def damping (e : Coordinates K) (H : ℕ) (δ : ℝ) (n : 𝓞 K) : ℝ :=
  OrdinaryLaw.mass ((H : 𝓞 K)*OrdinaryLaw.address e H n) * (OrdinaryLaw.mass n)⁻¹ / (1+δ)

theorem damping_at (hh : 0 < H) (y : GridSet K L Y) (v : ↥(cube e H)) :
    damping e H δ ((H : 𝓞 K)*y.val+v.val) =
      OrdinaryLaw.mass ((H : 𝓞 K)*y.val) *
      (OrdinaryLaw.mass ((H : 𝓞 K)*y.val+v.val))⁻¹ / (1+δ) := by
  rw [damping,← nsmul_eq_mul H y.val,cube_address e hh y v,nsmul_eq_mul]

private theorem factor_estimate {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hd : 0 ≤ δ) (h : |b-a⁻¹| ≤ δ*a⁻¹) :
    a*b/(1+δ) ∈ Set.Icc (0:ℝ) 1 ∧ 1 - a*b/(1+δ) ≤ 2*δ := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp h).1 ha.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp h).2 ha.le
  rw [mul_sub,mul_inv_cancel₀ ha.ne',mul_neg,mul_left_comm,mul_inv_cancel₀ ha.ne',mul_one] at h₁
  rw [mul_sub,mul_inv_cancel₀ ha.ne',mul_left_comm,mul_inv_cancel₀ ha.ne',mul_one] at h₂
  have hp : 0 < 1+δ := by positivity
  refine ⟨⟨by positivity,(div_le_iff₀ hp).mpr (by linarith only [h₂])⟩,?_⟩
  rw [sub_le_comm,le_div_iff₀ hp]
  linarith only [h₁,sq_nonneg δ]

theorem damping_bounds (G : AnnulusGrid e L Y H C δ) (hL : 0 < L)
    {n : 𝓞 K} (hn : n ∈ cells e L Y H) :
    damping e H δ n ∈ Set.Icc (0:ℝ) 1 ∧ 1 - damping e H δ n ≤ 2*δ := by
  obtain ⟨⟨y,v⟩,_,rfl⟩ := Finset.mem_image.mp hn
  dsimp only
  rw [damping_at G.side y v]
  have hY := G.large
  have hy : y.val ≠ 0 := fun hz => zero_outside (by positivity : 0 < 2*L) hY (hz ▸ y.property)
  have hh := G.side
  exact factor_estimate (OrdinaryLaw.mass_pos (mul_ne_zero (by exact_mod_cast hh.ne') hy))
    (by unfold OrdinaryLaw.mass; positivity) G.error (G.variation y v)

variable {I : Type} [Fintype I] (χ : I ↪ 𝓞 K) (U : Finset (𝓞 K)) (q : 𝓞 K → ℝ) (f : I → ℝ)

def damp (i : I) := if χ i ∈ U then q (χ i)*f i else 0

omit [NumberField K] [Fintype I] in
theorem damp_unit (hq : ∀ n ∈ U, q n ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, |f i| ≤ 1) (i : I) : |damp χ U q f i| ≤ 1 := by
  rw [damp]
  split
  next h =>
    rw [abs_mul,abs_of_nonneg (hq _ h).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hq _ h).2).trans (hf i)
  simp

theorem initial_damp {n : 𝓞 K} (hn : n ∈ U) :
    initial χ U (damp χ U q f) n =
      (OrdinaryLaw.mass n * q n / Fintype.card I) • broadcast χ f n := by
  rw [initial,ite_eq_left hn,broadcast,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : χ i = n
  · simp only [damp,he,ite_true,hn,Complex.real_smul,← Complex.ofReal_mul]
    congr 1
    ring
  simp only [ite_eq_right he,smul_zero]

end SarnakK.WeightedDescent.Harmonic
