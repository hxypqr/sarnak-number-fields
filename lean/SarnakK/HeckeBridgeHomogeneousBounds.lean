module

public import SarnakK.HeckeBridgeHomogeneous
public import SarnakK.HeckeBridgeSmoothCosts

/-!
# Uniform size estimates for homogeneous parts at both scales
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
open Interpolation Malcev Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s i h j N W q T C B Y u : ℕ} {ρ : ℝ} {P : Finset (𝓞 K)}
    {A : Type} [AddCommGroup A]

open Polynomial
variable {f g : 𝓞 K → ℝ} {d l m : ℕ}

local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin dK → ℝ)

def sampleRadius (e : Coordinates K) (s : ℕ) := s+1 + ⌈‖rawTime e 1‖⌉₊

theorem Samples.bound {t : 𝓞 K} (ht : Samples e s t) :
    ‖rawTime e t‖ ≤ (sampleRadius e s:ℝ) := by
  rcases ht with rfl|rfl|h
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  · simp
  exact h.raw.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))

def componentRadius (e : Coordinates K) (s : ℕ) := (s+1) * sampleRadius e s

theorem part_size (hf : (Terms.monomials e s).Spans f) (hj : j ≤ s)
    {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ t, ‖rawTime e t‖ ≤ (componentRadius e s:ℝ)*N → |f t| ≤ R)
    {t : 𝓞 K} (ht : Samples e s t) :
    (N:ℝ)^j * |part s j f t| ≤ R * blendNorm s := by
  obtain ⟨p,hp,he⟩ := hf.rays 0 t
  simp only [zero_add] at he
  rw [part_eq hp he,mul_comm,← abs_of_nonneg (pow_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) j),
    ← abs_mul,← blend_scale hp]
  apply blend_bound hR hj
  intro n _ hn
  rw [← Nat.cast_mul,← he]
  apply hb
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),componentRadius,Nat.cast_mul,Nat.cast_mul]
  rw [mul_assoc,mul_comm (N:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hn) ht.bound (norm_nonneg _) (by positivity)) (by positivity)

omit [NumberField K] in
theorem part_rational (hf : ∀ t, Denom q (f t)) (hj : j ≤ s) (t) :
    Denom (q*blendDen s) (part s j f t) := by
  apply denom_of_cong (m := 0)
  rw [part_eval]
  apply blend_cong hj
  intro n _ _
  obtain ⟨a,ha⟩ := hf (n • t)
  exact Cong.same ha

theorem Form.scale (hf : Form e j f) {g : E → ℝ}
    (hg : OnLines j g) (he : ∀ t, g (rawTime e t) = f t) (x : 𝓞 K) (r : ℝ) :
    g (r • rawTime e x) = f x * r^j := by
  obtain ⟨p,hp,h⟩ := hg 0 (rawTime e x)
  simp only [zero_add] at h
  have h' : p = monomial j (f x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    change p.eval (n:ℝ) = _
    rw [← h,Nat.cast_smul_eq_nsmul,← map_nsmul,he,hf.2,eval_monomial,mul_comm]
  rw [h,h',eval_monomial]

theorem Form.growth (hf : Form e j f) (hj : j ≤ s) (hN : 0 < N)
    (hb : ∀ t, Samples e s t → (N:ℝ)^j * |f t| ≤ W)
    {x : 𝓞 K} (hx : ‖rawTime e x‖ ≤ (B:ℝ)*N) :
    |f x| ≤ boxNat s dK B * (W:ℝ) := by
  obtain ⟨g,hg,he⟩ := extends_real hf.1
  have hs : Sampled s (s+1) ((W:ℝ)/(N:ℝ)^j) g := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := nodes_integral e le_rfl y hy
    rw [he,le_div_iff₀' (by positivity)]
    exact hb t (Or.inr (Or.inr ht))
  have hg' : OnLines s g := by
    intro b x
    obtain ⟨p,hp,h⟩ := hg b x
    exact ⟨p,hp.trans hj,h⟩
  have h' : ‖(N:ℝ)⁻¹ • rawTime e x‖ ≤ (B:ℝ)*(s+1:ℕ) := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
    refine hx.trans ?_
    rw [mul_comm (B:ℝ) (N:ℝ),← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_pos s)
  have ht := Interpolation.box_bound hg' le_rfl (Nat.cast_nonneg B) hs h'
  rw [hf.scale hg he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((N:ℝ)⁻¹)^j),inv_pow,
    ← div_eq_mul_inv,Fintype.card_fin,← box_cast,← mul_div_assoc] at ht
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (N:ℝ)^j)).mp ht

end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
