module

public import SarnakK.RaisingBridgeMovingTest

/-!
# Gluing the tests in separated windows

Coefficients can depend arbitrarily on the index. A common
exceptional set controls every gluing.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open MarkWave OrdinaryLaw Frequency
local notation "J" => Fin (Module.finrank ℚ K)

variable {ι : Type} [Fintype ι] {I : ι → Set (𝓞 K)}
    {L X H C D ρ : ℝ} {g : ι → 𝓞 K → ℂ} {a : ι → ℂ}

def windowSum (I : ι → Set (𝓞 K)) (g : ι → 𝓞 K → ℂ) (a : ι → ℂ) (n : 𝓞 K) :=
  ∑ i ∈ Finset.univ.filter (fun i => n ∈ I i), a i * g i n

theorem LocalWindows.glued (w : LocalWindows I L X H C) (hD : 0 ≤ D)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hg : WindowFactor I g H D ρ)
    (ha : ∀ i, ‖a i‖ ≤ 1) : MovingTest (windowSum I g a) L X H C D ρ := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    exact Finset.sum_eq_zero fun i hi => (hn (w.inside i (Finset.mem_filter.mp hi).2)).elim
  · intro n
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_) ?_
    · intro i hi
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans
        (hg.unit i n (Finset.mem_filter.mp hi).2)
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact w.overlap n
  obtain ⟨E,hE,hs⟩ := w.boundary ρ hρ hρ'
  refine ⟨E,hE,?_⟩
  intro n hn y hy
  have he := hs n hn y hy
  have hb : Finset.univ.filter (fun i => y ∈ I i) = Finset.univ.filter (fun i => n ∈ I i) := by
    ext i; simp only [Finset.mem_filter,he i]
  rw [windowSum,windowSum,hb,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => D*ρ) ?_) ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans
      (hg.osc i n h y ((he i).mp h) hy)
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc C]
  exact mul_le_mul_of_nonneg_right (w.overlap n) (by positivity)

end SarnakK.PrimeTransfer
