module

public import SarnakK.RaisingBridgeBuffer

/-!
# Tight support for raising and the two pullbacks

The mesh is a product (N = n h). Both directions use an enlargement
by (a^3), independent of the factorization. This lets two lower meshes
of different scales share an upper grid.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


theorem annulus_divide {p x : 𝓞 K} {a L n Y : ℝ}
    (ha : 0 < a) (hn : 0 < n) (hp : p ∈ annulus K a n)
    (hx : p*x ∈ annulus K L (n*Y)) :
    x ∈ annulus K (a*L) Y := by
  refine mem_annulus.mpr fun φ => ?_
  have h := mem_annulus.mp hp φ
  have h' := mem_annulus.mp hx φ
  simp only [map_mul,norm_mul] at h'
  constructor
  · refine le_of_mul_le_mul_left ?_ (mul_pos ha hn)
    calc
      _ = n*Y / L := by rw [mul_div_assoc',mul_assoc, mul_div_mul_left _ _ ha.ne']
      _ ≤ _ := h'.1
      _ ≤ _ := mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
  · refine le_of_mul_le_mul_left ?_ (div_pos hn ha)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)
      _ ≤ _ := h'.2
      _ = _ := by field_simp

theorem width_step {L a : ℝ} (hL : 1 < L) (ha : 1 < a) : 1 < a^3 * L :=
  hL.trans_le (le_mul_of_one_le_left (zero_lt_one.trans hL).le (one_le_pow₀ ha.le))

theorem tight_grid_push (e : Coordinates K) {L a : ℝ} (hL : 1 < L) (ha : 1 < a) :
    ∀ᶠ Y : ℝ in atTop, ∀ {h n : ℕ} {C C' δ δ' : ℝ},
      (G : AnnulusGrid e L Y h C δ) → (G' : AnnulusGrid e (a^3*L) Y (n*h) C' δ') →
      ∀ p ∈ annulus K a n, ∀ j v, ∃ x u, G'.toGrid.site x u = p * G.toGrid.site j v := by
  have hl := zero_lt_one.trans hL
  have ha₀ := zero_lt_one.trans ha
  filter_upwards [grid_margins e hL ha,grid_margins e (width_step hL ha) ha] with Y h₁ h₂
  intro h n C C' δ δ' G G' p hp j v
  refine (h₂ (n*h) G'.side).2 _ ?_
  have hx := annulus_product ha₀ (by positivity) (by positivity) hp ((h₁ h G.side).1 j v)
  rw [Nat.cast_mul,mul_assoc,show 2*(a^3*L)/a=a*(a*(2*L)) by field_simp]
  exact hx

theorem tight_grid_pull (e : Coordinates K) {L a : ℝ} (hL : 1 < L) (ha : 1 < a) :
    ∀ᶠ Y : ℝ in atTop, ∀ {h n N : ℕ} {C C' δ δ' : ℝ}, N = n*h →
      (G : AnnulusGrid e (a^3*L) Y h C δ) → (G' : AnnulusGrid e L Y N C' δ') →
      ∀ p ∈ annulus K a n, ∀ x : 𝓞 K, (∃ j v, G'.toGrid.site j v = p*x) →
        ∃ k u, G.toGrid.site k u = x := by
  have ha₀ := zero_lt_one.trans ha
  filter_upwards [grid_margins e hL ha,grid_margins e (width_step hL ha) ha] with Y h₁ h₂
  rintro h n N C C' δ δ' rfl G G' p hp x ⟨j,v,hx⟩
  have hn : 0 < n := Nat.pos_of_mul_pos_right G'.side
  have ht : p*x ∈ annulus K (a*(2*L)) (((n*h : ℕ) : ℝ)*Y) :=
    hx ▸ (h₁ (n*h) G'.side).1 j v
  rw [Nat.cast_mul,mul_assoc] at ht
  refine (h₂ h G.side).2 _ ?_
  rw [show 2*(a^3*L)/a=a*(a*(2*L)) by field_simp]
  exact annulus_divide ha₀ (by positivity) hp ht

end SarnakK.PrimeTransfer
