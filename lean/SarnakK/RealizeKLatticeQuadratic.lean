module

public import SarnakK.RealizeKLatticePair
public import SarnakK.PlaneKSymmetric

/-!
# An approximate quadratic primitive on a lattice chart

The alternating error is tested at the scaled generators themselves.
Summing over their pairs loses only a square in the rank, independent
of the integer coordinates of the two inputs.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {S : Finset (AddChar G ℂ)}
  {φ : G → AddChar G ℂ} {ρ ε : ℝ} {r : ℕ} (C : Chart S r)

abbrev Form (r : ℕ) := V r →ₗ[ℝ] V r →ₗ[ℝ] ℝ

def primitiveRadius (r : ℕ) (ρ : ℝ) := ρ / 8 / 9^r

theorem Chart.primitive (hr : ρ ≤ 1/4) (hφ : LocallyAdditive φ (bohr S ρ))
    (hε : 0 ≤ ε) (hs : ∀ x ∈ bohr S ρ, ∀ y ∈ bohr S ρ, ‖φ x y - φ y x‖ ≤ ε) :
    ∃ Q : Form r, ∀ x y, ‖C.log x‖ ≤ primitiveRadius r ρ →
      ‖C.log y‖ ≤ primitiveRadius r ρ →
      ‖Torus.phase (Q (C.log x+C.log y) (C.log x+C.log y) -
        Q (C.log x) (C.log x) - Q (C.log y) (C.log y)) - φ x y‖ ≤ (r:ℝ)^2 * ε := by
  obtain ⟨F⟩ := C.finite.frame
  let z (i j : Fin F.d) := φ (C.eval (F.gen i)) (C.eval (F.gen j))
  obtain ⟨Q,hQ⟩ := symmetric_quadratic F.coord z (fun _ _ => AddChar.norm_apply _ _)
  refine ⟨Q,fun x y hx hy => ?_⟩
  obtain ⟨m,hm,he,hb⟩ := F.expand _ (C.mem x)
  obtain ⟨n,hn,he',hb'⟩ := F.expand _ (C.mem y)
  have hp (a : ℝ) (ha : a ≤ primitiveRadius r ρ) : 9^r * a ≤ ρ/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ha
  have htm := hb.trans (hp _ hx)
  have htn := hb'.trans (hp _ hy)
  have hp' := C.expanded_pair hr hφ F.mem htm htn
  rw [← he,← he',C.proj,C.proj] at hp'
  rw [hp']
  refine le_trans (hQ _ _ m n ε hε hm hn ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr F.size) _) hε)
  intro i j
  have hi : ‖m i • F.gen i‖ ≤ ρ/8 :=
    (part_le_total _ _ (Finset.mem_univ i)).trans htm
  have hj : ‖n j • F.gen j‖ ≤ ρ/8 :=
    (part_le_total _ _ (Finset.mem_univ j)).trans htn
  have ha := hs _ (C.bounded_eval hr (C.lattice.zsmul_mem (F.mem i) _) hi)
    _ (C.bounded_eval hr (C.lattice.zsmul_mem (F.mem j) _) hj)
  rw [C.scaled_pair hr hφ (F.mem i) (F.mem j) hi hj,
    C.scaled_pair hr hφ (F.mem j) (F.mem i) hj hi,mul_comm (n j) (m i)] at ha
  exact ha

end SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
