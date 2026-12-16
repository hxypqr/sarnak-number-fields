module

public import SarnakK.RealizeKBohrWave
public import SarnakK.PlaneKBohrMass

/-!
# Large spectrum of a cutoff local character
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
  {S : Finset (AddChar G ℂ)} {φ : G → AddChar G ℂ}

omit [AddCommGroup G] in
theorem density_le_average {B : Set G} {c : ℝ} {f : G → ℝ}
    (hn : ∀ x, 0 ≤ f x) (hc : ∀ x ∈ B, c ≤ f x) : density B * c ≤ 𝔼 x, f x := by
  rw [density,Finset.expect_mul]
  refine Finset.expect_le_expect fun x _ => ?_
  split
  next hx => rw [one_mul]; exact hc _ hx
  rw [zero_mul]
  exact hn _

def waveSize (r : ℕ) : ℝ := ((1/32:ℝ)/100)^(2*r)

def wavePrice (r : ℕ) : ℝ := waveSize r * (waveSize r * (1/4))^2

theorem waveSize_pos (r : ℕ) : 0 < waveSize r := by unfold waveSize; positivity

theorem wavePrice_pos (r : ℕ) : 0 < wavePrice r := by unfold wavePrice waveSize; positivity

theorem waveSize_le (S : Finset (AddChar G ℂ)) :
    waveSize S.card ≤ density (bohr S (1/32)) :=
  bohr_mass S (by norm_num) (by norm_num)

theorem localWave_large (hφ : LocallyAdditive φ (bohr S (1/4))) (w : G) :
    ∃ χ : AddChar G ℂ, wavePrice S.card ≤ ‖coefficient (localWave w S φ) χ‖ := by
  obtain ⟨χ,hχ⟩ := two_to_coefficient (localWave_bound w S φ)
  have hc := coefficient_bound (localWave_bound w S φ) χ
  refine ⟨χ,le_trans ?_ (hχ.trans (by rw [pow_two]; exact mul_le_of_le_one_right (norm_nonneg _) hc))⟩
  change _ ≤ 𝔼 h, ‖autocorrelation (localWave w S φ) h‖^2
  refine (mul_le_mul_of_nonneg_right (waveSize_le S) (sq_nonneg _)).trans
    (density_le_average (fun _ => sq_nonneg _) fun h hh => ?_)
  have hp := waveSize_pos S.card
  apply pow_le_pow_left₀ (by positivity)
  rw [localWave_autocorrelation w hφ (bohr_mono (by norm_num) hh)]
  refine (mul_le_mul_of_nonneg_right (waveSize_le S) (by norm_num : (0:ℝ) ≤ 1/4)).trans
    (density_le_average (fun _ => mul_nonneg (cutoff_nonneg _ _) (cutoff_nonneg _ _))
      fun x hx => ?_)
  have hu := cutoff_inner (bohr_mono (by norm_num) (bohr_add hx hh))
  have hv := cutoff_inner (bohr_mono (by norm_num) hx)
  exact (show (1:ℝ)/4 = 1/2 * (1/2) by norm_num).trans_le
    (mul_le_mul hu hv (by norm_num) (cutoff_nonneg _ _))

end SarnakK.Hecke.CoordinateInverse.Derivative
