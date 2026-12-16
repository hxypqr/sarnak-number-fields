module

public import SarnakK.DetectKLinear

/-!
# Averaging a periodic observable along a degree-one path
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {M L B r : ℕ} (A : X.CentralData 1 M)


open Central

variable {g : 𝓞 K → X.G} {ψ : X.G → ℂ} {m : ℤ}
local notation "dK" => Module.finrank ℚ K

def shifted (X : PolynomialSpace e) (g : 𝓞 K → X.G) (ψ : X.G → ℂ)
    (x : X.I → ℝ) (t : Parameters dK) := ψ (X.coord.symm (x + X.coord (g (e.symm t))))

def profile (X : PolynomialSpace e) (L : ℕ) (g : 𝓞 K → X.G) (ψ : X.G → ℂ)
    (x : X.I → ℝ) :=
  𝔼 z : Fin dK → Fin L, shifted X g ψ x (gridPoint z)

variable {A} (h : CentralSignal A L g ψ m)

include h in
theorem profile_mean : (M:ℝ)⁻¹ ≤ ‖profile X L g ψ 0‖ := by
  have he : profile X L g ψ 0 = cubeMean e L ψ g := by
    rw [← cube_average]
    simp only [profile,shifted,zero_add,Equiv.symm_apply_apply,Central.average,Function.comp_apply]
  rw [he]
  exact h.mean

include h in
theorem profile_good (hg : X.ExactGrid) (hL : 0 < L) : Good M (profile X L g ψ) := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  constructor
  · intro i x n
    let b := X.coord.symm (Pi.single i (n:ℝ))
    have hb : b ∈ X.lattice := by
      apply (hg _).mpr
      intro j
      rw [show X.coord b = _ from X.coord.apply_symm_apply _,Pi.single_apply]
      split
      · exact ⟨n,rfl⟩
      exact ⟨0,by simp⟩
    apply Finset.expect_congr rfl
    intro z _
    dsimp only [shifted]
    rw [add_right_comm]
    have he (v : X.I → ℝ) : X.coord.symm (v + Pi.single i (n:ℝ)) = X.coord.symm v * b := by
      apply X.coord.injective
      rw [A.linear_coord,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
        show X.coord b = _ from X.coord.apply_symm_apply _]
    rw [he,h.lattice _ _ hb]
  intro x y
  rw [profile,profile,← Finset.expect_sub_distrib]
  apply Periodic.avg_norm
  intro z
  dsimp only [shifted]
  refine (h.lip _ _).trans_eq ?_
  rw [A.linear_difference,Equiv.apply_symm_apply,Equiv.apply_symm_apply,add_sub_add_right_eq_sub]

include h in
theorem profile_axis : Axis A.j m (profile X L g ψ) := by
  intro x t
  rw [profile,profile,Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro z _
  dsimp only [shifted]
  have he (v : X.I → ℝ) : X.coord.symm (v + Pi.single A.j t) = A.Z.z t * X.coord.symm v := by
    apply X.coord.injective
    rw [A.linear_coord,Equiv.apply_symm_apply,Equiv.apply_symm_apply,A.axis_single,add_comm]
  rw [add_right_comm,he,h.character]

include h in
theorem profile_shift (hL : 0 < L) (j : Fin dK) :
    SmallShift (profile X L g ψ) (X.coord (g (timeBasis e j))) (2/L) := by
  intro x
  have he (t : Parameters dK) :
      shifted X g ψ (x + X.coord (g (timeBasis e j))) t =
        shifted X g ψ x (t + Pi.single j 1) := by
    simp only [shifted,map_add,A.linear_path h.path h.initial,timeBasis]
    rw [add_right_comm,add_assoc]
  simp only [profile,he]
  exact boundary hL (shifted X g ψ x) (fun t => h.unit _) j

include h in
theorem resonant_row (hg : X.ExactGrid) (hM : 4 ≤ M)
    (hr : Fintype.card X.I ≤ r) (hL : 0 < L) :
    ∃ k : X.I → ℤ, k A.j = m ∧ (∀ i, (k i).natAbs ≤ budget M r) ∧
      ∀ j, ∃ n : ℤ, |form k (X.coord (g (timeBasis e j))) - (n:ℝ)| ≤ 2*budget M r/L := by
  have hm : m.natAbs ≤ M := by exact_mod_cast (show (m.natAbs:ℤ) ≤ M by simpa using h.height)
  obtain ⟨k,hk,hk',hh⟩ := Periodic.row hM (profile_good h hg hL) hm
    (profile_axis h) (profile_mean h) hr
  exact ⟨k,hk,hk',fun j => hh _ L (profile_shift h hL j)⟩

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
