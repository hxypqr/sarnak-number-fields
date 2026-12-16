module

public import SarnakK.SignBridgeFlags

/-!
# A line cube is an average over finitely many patterns
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {G : Type} [AddCommGroup G] {s k : ℕ}

theorem corners_zero (w : Fin 0 → Flag k) (F : G → ℂ) (a x : G) :
    corners w F a x = F x := by
  have hi : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    rw [← Finset.powerset_univ,show (Finset.univ : Finset (Fin 0)) = ∅ from
      Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i,Finset.powerset_empty]
  simp only [corners,hi,Finset.prod_singleton,coeff_empty,zero_smul,add_zero,Finset.card_empty,
    vertexConj,ite_eq_left (show Even 0 from ⟨0,rfl⟩)]

theorem diff_line (hk : 0 < k) (a : G) (F : G → ℝ) :
    (diff (line hk a)).avg F = 𝔼 t : Flag k, F (jump t • a) := by
  rw [diff,Law.pair_avg,← Finset.univ_product_univ,Finset.expect_product]
  simp only [jump,sub_smul,natCast_zsmul]
  rfl

variable [Fintype G]

theorem line_expansion (hk : 0 < k) (s : ℕ) (a : G) (F : G → ℂ) :
    mixed (List.replicate s (line hk a)) F =
      𝔼 w : Fin s → Flag k, 𝔼 x : G, (corners w F a x).re := by
  induction s generalizing F with
  | zero =>
    simp only [List.replicate_zero,mixed_nil,uniform_avg,corners_zero,Fintype.expect_const]
  | succ s ih =>
    rw [List.replicate_succ,mixed_cons,diff_line]
    simp only [ih]
    let H (p : Flag k × (Fin s → Flag k)) := 𝔼 x : G, (corners p.2 (vdiff F (jump p.1 • a)) a x).re
    calc
      _ = 𝔼 p, H p := by
        conv_rhs => rw [← Finset.univ_product_univ,Finset.expect_product]
      _ = _ := by
        refine Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (s+1) => Flag k)) _ _ fun p => ?_
        change _ = 𝔼 x : G, (corners (Fin.cons p.1 p.2 : Fin (s+1) → Flag k) F a x).re
        simp only [corners_succ,H]

end SarnakK.PrimeTransfer.MarkWave.Short
