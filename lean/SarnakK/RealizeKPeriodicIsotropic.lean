module

public import SarnakK.RealizeKPeriodicDual

/-!
# Periodic two-step obstruction from small translations

The alternating form vanishes on the common kernel of all short
horizontal relations. The number of Fourier samples need only exceed
the squared reciprocal signal.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}
  {χ : Fin r → AddChar G ℂ} {ρ : ℝ}
variable {M : ℕ} {f : G → ℂ} {δ : ℝ} {Ω : Form r}

def Isotropic (χ : Fin r → AddChar G ℂ) (Ω : Form r) (D : ℝ) : Prop :=
  ∀ v w, Respects χ D v → Respects χ D w → Ω v w = 0

theorem isotropic_of_short (hr : 0 < ρ) (hr' : ρ ≤ 1/4)
    (h : ∀ t u, ‖logs χ t‖ ≤ ρ → ‖logs χ u‖ ≤ ρ → Ω (logs χ t) (logs χ u) = 0) :
    Isotropic χ Ω (9^r/ρ) := by
  obtain ⟨F⟩ := (preimage_finite χ).frame
  have he (i j : Fin F.d) (hi : ‖F.gen i‖ ≤ ρ) (hj : ‖F.gen j‖ ≤ ρ) :
      Ω (F.gen i) (F.gen j) = 0 := by
    have h₁ : logs χ (recover χ (F.gen i)) = F.gen i :=
      recover_back χ (F.mem i) (hi.trans hr')
    have h₂ : logs χ (recover χ (F.gen j)) = F.gen j :=
      recover_back χ (F.mem j) (hj.trans hr')
    rw [← h₁,← h₂]
    exact h _ _ (h₁.symm ▸ hi) (h₂.symm ▸ hj)
  intro v w hv hw
  rw [frame_sum F v,frame_sum F w,map_sum Ω,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul Ω,LinearMap.smul_apply,map_smul]
  by_cases hi : ‖F.gen i‖ ≤ ρ
  · by_cases hj : ‖F.gen j‖ ≤ ρ
    · rw [he i j hi hj,smul_zero,smul_zero]
    rw [hw.zero_long hr _ _ (lt_of_not_ge hj),zero_smul,smul_zero]
  rw [hv.zero_long hr _ _ (lt_of_not_ge hi),zero_smul]

def Translates (f : G → ℂ) (δ : ℝ) (t : G) (a : AddChar G ℂ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, ‖f (x+t) - f x * a x * z‖ ≤ δ

theorem Translates.large {t : G} {a : AddChar G ℂ} (ht : Translates f δ t a)
    (hb : 2*δ ≤ ‖𝔼 x, f x‖) : δ ≤ ‖coefficient f a‖ := by
  obtain ⟨z,hz,he⟩ := ht
  have hs : (𝔼 x, f x) = 𝔼 x, f (x+t) :=
    (Fintype.expect_equiv (Equiv.addRight t) _ f (fun _ => rfl)).symm
  have h : ‖(𝔼 x, f x) - coefficient f a * z‖ ≤ δ := by
    rw [hs,coefficient,Finset.expect_mul,← Finset.expect_sub_distrib]
    exact (norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun x _ => he x)
  have hh := norm_sub_norm_le (𝔼 x, f x) (coefficient f a * z)
  rw [norm_mul,hz,mul_one] at hh
  linarith

theorem isotropic_of_translates (hf : ∀ x, ‖f x‖ ≤ 1)
    (hb : 2*δ ≤ ‖𝔼 x, f x‖) (hd : 0 ≤ δ)
    (hm : 1 < (M:ℝ)*δ^2) (hr : 0 < ρ) (hr' : ρ ≤ 1/4)
    (a : G → AddChar G ℂ)
    (ht : ∀ t, ‖logs χ t‖ ≤ ρ → ∀ j : ℕ, j < M → Translates f δ (j • t) (j • a t))
    (hΩ : ∀ t u, ‖logs χ t‖ ≤ ρ → ‖logs χ u‖ ≤ ρ →
      Torus.phase (Ω (logs χ t) (logs χ u)) = a t u * conj (a u t))
    (hs : ∀ v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → (M:ℝ)^2*|Ω v w| ≤ 1/2) :
    Isotropic χ Ω (9^r/ρ) := by
  have hp (t : G) (h : ‖logs χ t‖ ≤ ρ) :=
    short_order (χ := a t) hf hm (fun j hj => (ht t h j hj).large hb) hd
  exact isotropic_of_short hr hr' fun t u h₁ h₂ =>
    alternating_zero (hs _ _ h₁ h₂) (hp t h₁) (hp u h₂) (hΩ t u h₁ h₂)

end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
