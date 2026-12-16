module

public import SarnakK.PlaneKLatticeSubgroup

/-!
# A logarithmic lattice chart for every cyclic Bohr neighbourhood

Adjoining the standard character makes the coordinate map faithful,
increasing the rank by at most one.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open scoped Classical BigOperators
open Real

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}

def chart_of {S T : Finset (AddChar G ℂ)} (h : S ⊆ T)
    (χ : Fin r → AddChar G ℂ) (hr : T.card ≤ r) (ht : ∀ i, χ i ∈ T)
    (hs : ∀ ψ ∈ T, ∃ i, χ i = ψ) (hj : ∃ i, Function.Injective (χ i)) : Chart S r where
  log x i := angle (χ i) x
  lattice := preimage χ
  finite := preimage_finite χ
  eval := recover χ
  mem := preimage_mem χ
  proj := recover_log χ hj
  back _ := recover_back χ
  add _ hu _ := recover_add χ hj hu
  half x i := angle_bound (χ i) x
  carry x y i := angle_carry (χ i) x y
  small := by
    intro v hv _ ψ hψ
    obtain ⟨i,rfl⟩ := hs ψ (h hψ)
    have h₀ : Torus.phase 0 = 1 := by simp [Torus.phase]
    rw [← recover_phase χ hv,← h₀]
    refine (Torus.phase_lip ..).trans ?_
    rw [sub_zero,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (by norm_num)
  narrow := by
    refine ⟨T,hr,fun ρ hρ x hx => (pi_norm_le_iff_of_nonneg hρ).mpr fun i => ?_⟩
    exact (Real.norm_eq_abs _).le.trans ((angle_chord (χ i) x).trans (hx _ (ht i)))

theorem cyclic_chart {M : ℕ} [NeZero M] (S : Finset (AddChar (ZMod M) ℂ)) :
    ∃ r ≤ S.card+1, Nonempty (Chart S r) := by
  let T := Insert.insert ZMod.stdAddChar S
  let χ (i : Fin T.card) := (T.equivFin.symm i).val
  have hs (ψ) (hψ : ψ ∈ T) : ∃ i, χ i = ψ :=
    ⟨T.equivFin ⟨ψ,hψ⟩,by simp [χ]⟩
  have hj : ∃ i, Function.Injective (χ i) := by
    obtain ⟨i,hi⟩ := hs ZMod.stdAddChar (Finset.mem_insert_self _ _)
    exact ⟨i,by rw [hi]; exact ZMod.injective_stdAddChar⟩
  exact ⟨T.card,Finset.card_insert_le ..,
    ⟨chart_of (Finset.subset_insert _ _) χ le_rfl (fun i => (T.equivFin.symm i).property) hs hj⟩⟩

end SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
