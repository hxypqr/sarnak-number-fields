module

public import SarnakK.RealizeKPeriodicOrder

/-!
# Short horizontal relations from a lattice frame

The lattice contains the integer axes, hence its dual coordinates are
integer rows. Every coordinate corresponding to a generator longer
than the cutoff gives a short row annihilating the entire character
orbit.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}
  {χ : Fin r → AddChar G ℂ} {ρ : ℝ}

def logs (χ : Fin r → AddChar G ℂ) (t : G) : V r := fun i => angle (χ i) t

def atChar (χ : Fin r → AddChar G ℂ) (m : Fin r → ℤ) := ∑ i, m i • χ i

def pairInt (v : V r) (m : Fin r → ℤ) := ∑ i, v i * (m i:ℝ)

def Respects (χ : Fin r → AddChar G ℂ) (D : ℝ) (v : V r) : Prop :=
  ∀ m : Fin r → ℤ, (∀ i, |(m i:ℝ)| ≤ D) → atChar χ m = 0 → pairInt v m = 0

theorem atChar_apply (m : Fin r → ℤ) (x : G) :
    atChar χ m x = Torus.phase (pairInt (logs χ x) m) := by
  simp only [atChar,AddChar.sum_apply,AddChar.zsmul_apply,pairInt,phase_sum,phase_zpow,
    logs,angle_phase]

def axis (i : Fin r) : V r := fun j => if j=i then 1 else 0

theorem axis_bound (i : Fin r) : ‖axis i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  unfold axis
  split <;> simp

theorem axis_mem (χ : Fin r → AddChar G ℂ) (i : Fin r) : axis i ∈ preimage χ := by
  refine ⟨0,fun j => ?_⟩
  by_cases hj : j=i
  · have he := Torus.phase_periodic 0 1
    simpa [axis,hj] using he.trans (show Torus.phase 0 = χ i 0 by simp [Torus.phase])
  simp [axis,hj,Torus.phase]

theorem by_axis (v : V r) : v = ∑ i, v i • axis i := by
  ext i
  simp [Finset.sum_apply,axis]

theorem from_axes {W : Type} [AddCommMonoid W] [Module ℝ W] (f g : V r →ₗ[ℝ] W)
    (he : ∀ j, f (axis j) = g (axis j)) (v : V r) : f v = g v := by
  rw [by_axis v,map_sum,map_sum]
  simp only [map_smul,he]

theorem frame_sum (F : Frame (preimage χ) r) (v : V r) :
    v = ∑ i, F.coord i v • F.gen i := by
  let g := ∑ i, (F.coord i).smulRight (F.gen i)
  have he (v : V r) : g v = ∑ i, F.coord i v • F.gen i := by
    simp only [g,LinearMap.sum_apply,LinearMap.smulRight_apply]
  rw [← he]
  refine from_axes LinearMap.id g (fun j => ?_) v
  obtain ⟨m,hm,h,_⟩ := F.expand _ (axis_mem χ j)
  rw [LinearMap.id_apply,he]
  simpa only [hm,Int.cast_smul_eq_zsmul] using h

theorem frame_dual (F : Frame (preimage χ) r) (i : Fin F.d) :
    ∃ m : Fin r → ℤ, (∀ j, |(m j:ℝ)| * ‖F.gen i‖ ≤ 9^r) ∧ atChar χ m = 0 ∧
      ∀ v, F.coord i v = pairInt v m := by
  choose a ha _ hb using fun j => F.expand _ (axis_mem χ j)
  let m (j : Fin r) := a j i
  have he (v : V r) : F.coord i v = pairInt v m := by
    conv_lhs => rw [by_axis v]
    simp only [map_sum,map_smul,ha,smul_eq_mul,pairInt,m]
  refine ⟨m,fun j => ?_,?_,he⟩
  · have h := (part_le_total _ _ (Finset.mem_univ i)).trans (hb j)
    rw [← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (axis_bound _))
  ext x
  obtain ⟨u,hu,_,_⟩ := F.expand _ (preimage_mem χ x)
  rw [atChar_apply,← he]
  change Torus.phase (F.coord i (fun j => angle (χ j) x)) = _
  rw [hu]
  simpa using (Torus.phase_periodic 0 (u i)).trans
    (show Torus.phase 0 = (0 : AddChar G ℂ) x by simp [Torus.phase])

theorem Respects.zero_long {v : V r} (hv : Respects χ (9^r/ρ) v) (hp : 0 < ρ)
    (F : Frame (preimage χ) r) (i : Fin F.d) (hi : ρ < ‖F.gen i‖) :
    F.coord i v = 0 := by
  obtain ⟨m,hm,h,he⟩ := frame_dual F i
  rw [he]
  exact hv m (fun j => (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hi.le
    (abs_nonneg _)).trans (hm j))) h

end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
