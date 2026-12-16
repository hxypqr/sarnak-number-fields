module

public import SarnakK.RealizeKThreeInner
public import SarnakK.RealizeKThreeSymmetry
public import SarnakK.PlaneKLatticeChart
public import SarnakK.PlaneKLocalized

/-!
# A localized quadratic correlation on an arbitrary cyclic group

This combines dense derivative spectra, symmetry, the short lattice
frame and Fourier localization. The estimate is uniform in the cyclic
modulus, including even and composite moduli.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate
open Cost

variable {G : Type} [AddCommGroup G] [Fintype G] {z N : ℕ}
  {S T : Finset (AddChar G ℂ)} {φ : G → AddChar G ℂ}

omit [Fintype G] in
theorem restrict_additive {ρ : ℝ} (h : LocallyAdditive φ (bohr S (1/4)))
    (hst : S ⊆ T) (hr : ρ ≤ 1/4) : LocallyAdditive φ (bohr T ρ) := by
  have hs : bohr T ρ ⊆ bohr S (1/4) := fun _ hx χ hχ => (hx χ (hst hχ)).trans hr
  exact fun x hx y hy hxy => h x (hs hx) y (hs hy) (hs hxy)

theorem controlled_symmetry (hz : 0 < z) (hs : S.card ≤ Cost.rank z)
    (h : LocallyAdditive φ (bohr S (1/4)))
    (hb : SkewBound φ (bohr S (1/4)) (((Cost.signal z:ℝ)⁻¹)^4)) :
    ∃ T : Finset (AddChar G ℂ), T.card ≤ S.card + Cost.rows z ∧ S ⊆ T ∧
      ∀ x ∈ bohr T (Cost.radius z:ℝ)⁻¹, ∀ y ∈ bohr T (Cost.radius z:ℝ)⁻¹,
        ‖φ x y - φ y x‖ ≤ (Cost.tolerance z:ℝ)⁻¹ := by
  have := signal_pos hz
  have := tolerance_pos hz
  exact symmetry h hb (by positivity) (by positivity) (rows_pos hz) (steps_pos hz)
    (rows_good hz) (steps_good hz) (by positivity) (radius_good hz) (wave_good hz hs)

set_option maxHeartbeats 600000 in
theorem quadratic_cyclic [NeZero N] {f : ZMod N → ℂ} (hz : 0 < z)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : (Cost.power z:ℝ)⁻¹ ≤ gowersPower 2 f) :
    ∃ T : Finset (AddChar (ZMod N) ℂ), ∃ r ≤ Cost.rank z, ∃ C : Lattice.Chart T r,
      ∃ Q : Lattice.Form r, ∃ (y : ZMod N) (χ : AddChar (ZMod N) ℂ),
      ((Cost.inner z:ℝ)⁻¹/100)^(2*r) * ((Cost.signal z:ℝ)⁻¹/2) ≤
        ‖coefficient (fun t => f (y+t) * Torus.phase (Q (C.log t) (C.log t)) *
          tent (1/4) (C.log t)) χ‖ := by
  have := power_pos hz
  have := subset_pos hz
  have := inner_pos z
  have hp : 0 < (Cost.power z:ℝ)⁻¹ := by positivity
  have hd := half_pos hp
  have hη : 0 < (Cost.subset z:ℝ)⁻¹ := by positivity
  obtain ⟨H,ψ,B,S,φ,h,hc⟩ := local_spectrum hf hp hu
  rw [subset_inv] at h
  have hs := rank_base z h.rank
  have hb := skew_of_spectrum h.additive h.difference hf hd.le hη.le h.many hc
  rw [signal_inv] at hb
  obtain ⟨T,hT,hst,ht⟩ := controlled_symmetry hz (by omega) h.additive hb
  obtain ⟨r,hr,⟨C⟩⟩ := Lattice.cyclic_chart T
  have hR : r ≤ Cost.rank z := by omega
  have hφ := restrict_additive h.additive hst (radius_le hz)
  obtain ⟨Q,hQ⟩ := C.primitive (radius_le hz) hφ (by positivity) ht
  have hi := inner_primitive hz hR
  have hi' := inner_signal hz
  rw [← signal_inv] at hi'
  have hq := tolerance_good hz hR
  rw [← signal_inv] at hq
  obtain ⟨y,χ,hh⟩ := localized_frequency C Q (restrict_additive h.additive hst le_rfl)
    h.difference hf hd hη h.many hc (by positivity) (inner_small z)
    (by norm_num : (0:ℝ) < 1/4) hi'
    (fun x y hx hy => (hQ x y (hx.trans hi) (hy.trans hi)).trans hq)
  rw [signal_inv] at hh
  exact ⟨T,r,hR,C,Q,y,χ,hh⟩

end SarnakK.Hecke.CoordinateInverse.Derivative
