module

public import SarnakK.KaiKResidueGeoDefs
public import SarnakK.KaiKSmallCount

/-! # Counting the cells meeting thin archimedean slabs -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "V" => mixedEmbedding.mixedSpace K
local notation "J" => Fin (Module.finrank ℚ K)

open Slab
variable {N D m : ℕ}

theorem piece_scale (hD : 0 < D) (hd : D ≤ N) :
    0 < N/D ∧ (N:ℝ)/(2*D) ≤ ((N/D:ℕ):ℝ) ∧ ((N/D:ℕ):ℝ)*D ≤ N := by
  have hp := Nat.div_pos hd hD
  have hu : N < (N/D+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  refine ⟨hp,(div_le_iff₀ (by positivity)).mpr ?_,by exact_mod_cast Nat.div_mul_le_self N D⟩
  have hh : N ≤ N/D * (2*D) := by nlinarith
  exact_mod_cast hh

private theorem translated_slice (e : Coordinates K) (hN : m*D ≤ N)
    {x : R} (hx : x ∈ centredBox e N) {i : ℕ} (hi : i < D) :
    x + ((3*m*i:ℕ):𝓞 K) ∈ centredBox e (↑(Slab.width e * N):ℝ) := by
  rw [mem_centredBox,Nat.floor_natCast] at hx ⊢
  intro j
  rw [map_add,Pi.add_apply,← nsmul_one,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  have ha : 3*m*i ≤ 12*N := by nlinarith
  have hb : (e 1 j).natAbs ≤ ∑ k, (e 1 k).natAbs :=
    Finset.single_le_sum (f:=fun k => (e 1 k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  refine (Nat.add_le_add (hx j) (Nat.mul_le_mul ha hb)).trans_eq ?_
  unfold Slab.width
  ring

private theorem count_slice (e : Coordinates K) (hN : m*D ≤ N) (hm : 0 < m)
    (w : InfinitePlace K) :
    (slice e N m w).card * D ≤ (centredBox e (↑(Slab.width e * N):ℝ)).card := by
  conv_lhs => rhs; rw [← Finset.card_range D]
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun a => a.1 + ((3*m*a.2:ℕ):𝓞 K))
  · rintro ⟨x,i⟩ hi
    obtain ⟨hx,hi'⟩ := Finset.mem_product.mp hi
    exact translated_slice e hN (Finset.mem_filter.mp hx).1 (Finset.mem_range.mp hi')
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
  have hx' := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
  have hy' := (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
  change x + ((3*m*i:ℕ):𝓞 K) = y + ((3*m*j:ℕ):𝓞 K) at he
  rcases lt_trichotomy i j with h | rfl | h
  · exact (separate hm hx' hy' h he).elim
  · exact Prod.ext (add_right_cancel he) rfl
  · exact (separate hm hy' hx' h he.symm).elim

theorem bad_cells (e : Coordinates K) : BadBound e := by
  refine ⟨((Slab.factor e:ℝ)+1)*3^dK,by positivity,?_⟩
  intro N D hD hd A hA
  obtain ⟨hm,hs,_⟩ := piece_scale hD hd
  let S := Finset.univ.biUnion (slice e N (N/D))
  have hsub : (A.filter fun x => ¬ Good N D x) ⊆ S := by
    intro x hx
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    unfold Good at h
    push Not at h
    obtain ⟨w,hw⟩ := h
    exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hA hx,hw.le.trans hs⟩⟩
  have hc : (A.filter fun x => ¬ Good N D x).card * D ≤
      Slab.factor e * (centredBox e N).card := by
    refine (Nat.mul_le_mul_right D ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun w _ => (count_slice e (Nat.div_mul_le_self N D) hm w).trans
      (enlarged_card e N)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Slab.factor,mul_assoc]
  rw [centredBox_card,Nat.floor_natCast] at hc
  have hl : 2*N + 1 ≤ 3*N := by omega
  have hh := hc.trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left hl dK))
  rw [mul_pow,← mul_assoc] at hh
  exact_mod_cast hh

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
