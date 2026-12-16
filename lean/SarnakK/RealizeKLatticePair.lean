module

public import SarnakK.RealizeKLatticeLinear

/-!
# Pulling the local pairing back to short lattice vectors
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
open scoped Classical BigOperators ComplexConjugate

variable {G I : Type} [AddCommGroup G] {S : Finset (AddChar G ℂ)} {φ : G → AddChar G ℂ}
  {ρ : ℝ} {r : ℕ} (C : Chart S r)

theorem Chart.local_eval : Local C.eval C.lattice ρ :=
  fun v hv w hw _ _ _ => C.add v hv w hw

theorem Chart.bounded_eval (hr : ρ ≤ 1/4) {v : V r} (hv : v ∈ C.lattice)
    (hn : ‖v‖ ≤ ρ/8) : C.eval v ∈ bohr S ρ :=
  bohr_mono (by linarith) (C.small v hv (by linarith))

theorem Chart.local_frequency (hr : ρ ≤ 1/4) (hφ : LocallyAdditive φ (bohr S ρ)) :
    Local (φ ∘ C.eval) C.lattice (ρ/8) := by
  intro v hv w hw hn hm hs
  simp only [Function.comp_apply]
  rw [C.add _ hv _ hw]
  apply hφ _ (C.bounded_eval hr hv hn) _ (C.bounded_eval hr hw hm)
  rw [← C.add _ hv _ hw]
  exact C.bounded_eval hr (C.lattice.add_mem hv hw) hs

theorem char_sum (χ : AddChar G ℂ) (a : I → G) (s : Finset I) :
    χ (∑ i ∈ s, a i) = ∏ i ∈ s, χ (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,AddChar.map_add_eq_mul,ih]

theorem char_pair (χ : AddChar G ℂ) (x : G) (m n : ℤ) :
    (m • χ) (n • x) = (χ x)^(m*n) := by
  rw [AddChar.zsmul_apply,AddChar.map_zsmul_eq_zpow,mul_comm m n,zpow_mul]

theorem char_pair_sum [Fintype I] (ψ : I → AddChar G ℂ) (x : I → G) (m n : I → ℤ) :
    (∑ i, m i • ψ i) (∑ j, n j • x j) =
      ∏ i, ∏ j, (ψ i (x j))^(m i*n j) := by
  rw [AddChar.sum_apply]
  exact Finset.prod_congr rfl fun i _ => by rw [char_sum]; simp only [char_pair]

theorem Chart.scaled_pair (hr : ρ ≤ 1/4) (hφ : LocallyAdditive φ (bohr S ρ))
    {v w : V r} (hv : v ∈ C.lattice) (hw : w ∈ C.lattice) {m n : ℤ}
    (hm : ‖m • v‖ ≤ ρ/8) (hn : ‖n • w‖ ≤ ρ/8) :
    φ (C.eval (m • v)) (C.eval (n • w)) = (φ (C.eval v) (C.eval w))^(m*n) := by
  have he := (C.local_frequency hr hφ).zsmul hv _ hm
  simp only [Function.comp_apply] at he
  rw [he,C.local_eval.zsmul hw _ hn,char_pair]

theorem Chart.expanded_pair [Fintype I] (hr : ρ ≤ 1/4) (hφ : LocallyAdditive φ (bohr S ρ))
    {v : I → V r} (hv : ∀ i, v i ∈ C.lattice) {m n : I → ℤ}
    (hm : ∑ i, ‖m i • v i‖ ≤ ρ/8) (hn : ∑ i, ‖n i • v i‖ ≤ ρ/8) :
    φ (C.eval (∑ i, m i • v i)) (C.eval (∑ i, n i • v i)) =
      ∏ i, ∏ j, (φ (C.eval (v i)) (C.eval (v j)))^(m i*n j) := by
  have he := (C.local_frequency hr hφ).expansion hv hm
  simp only [Function.comp_apply] at he
  rw [he,C.local_eval.expansion hv hn,char_pair_sum]

end SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
