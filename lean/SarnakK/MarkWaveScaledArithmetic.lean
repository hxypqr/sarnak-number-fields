module

public import SarnakK.MarkWaveScaledFlag
public import SarnakK.MarkWaveScaledLattice

/-!
# Closure of rational flag geometry under lattice rescaling
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s t u : ℕ} {F : Flag e S d k s}

theorem Arithmetic.scaled (h : F.Arithmetic) (A : Triangular F.space.coord)
    (ht : 0 < t) (hd : k.factorial ∣ t) (hu : k*t ≤ u) (hb : dilationCost s k t ≤ u)
    (g : 𝓞 K → B) : (F.scale h ht hu g).Arithmetic := by
  have hk : k ≤ u := (Nat.le_mul_of_pos_right _ ht).trans hu
  have hp := h.pos.trans_le hk
  have ht' : (0:ℝ) < t := by positivity
  have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have he := F.scaled_coord h ht hu g
  refine ⟨hp,h.degree_pos,(h.law.dilate ht he).mono le_rfl hb,?_,?_,h.diameter,?_,?_⟩
  · obtain ⟨m,hm,hm',hl⟩ := h.lattice
    exact ⟨m*t,(Nat.mul_le_mul_right _ hm).trans hu,Nat.mul_pos hm' ht,
      hl.dilate ht ((Nat.dvd_factorial hm' hm).trans hd) he⟩
  · intro x
    obtain ⟨a,z,hz,hx,ha⟩ := A.reps ht x
    refine ⟨a,z,hz,hx,?_⟩
    rw [F.scaled_norm]
    exact (div_le_one_of_le₀ ha ht'.le).trans (by exact_mod_cast hp)
  · intro x
    rw [F.scaled_norm]
    refine (h.size _).trans ?_
    have h₁ : (k:ℝ)*t ≤ u := by exact_mod_cast hu
    rw [← mul_div_assoc,le_div_iff₀ ht',mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  intro x
  rw [F.scaled_norm]
  exact (min_le_min le_rfl (div_le_self (norm_nonneg _) ht₁)).trans
    ((h.lower _).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (conjugate_mono hk)) dist_nonneg))

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
