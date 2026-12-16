module

public import SarnakK.RowBridgeChebyshev
public import SarnakK.LawEntropyGeometry

/-!
# Estimating suffix labels from the norms of complete rows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

open NumberField CellLaw

variable {K S : Type} [Field K] [NumberField K]
    [Fintype S] [DecidableEq S] {I : S → Type} [∀ s, Nonempty (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K))
    (hc : Pairwise (fun i j => IsCoprime (p i) (p j)))
    {H Z : ℝ} (hH : 1 ≤ H)
    (hlo : ∀ i, H^3 ≤ (Ideal.absNorm (p i) : ℝ))
    (hhi : ∀ d, (Ideal.absNorm (rowModulus p d) : ℝ) ≤ Z)

include hc hH hlo hhi in
theorem label_norm_budget (hs : 5 ≤ Fintype.card S) (i : Σ s, I s) :
    (Ideal.absNorm (p i) : ℝ) ≤ Z / H^12 := by
  obtain ⟨s,j⟩ := i
  let d : ∀ s, I s := Function.update (fun s => Classical.arbitrary (I s)) s j
  have hd : d s = j := Function.update_self _ _ _
  have hu := hhi d
  rw [rowModulus_product p hc,map_prod,Nat.cast_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)] at hu
  rw [hd] at hu
  rw [le_div_iff₀ (by positivity : 0 < H^12)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hu
  calc
    _ = (H^3)^4 := by ring
    _ ≤ ∏ _t ∈ Finset.univ.erase s, H^3 := by
      rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ s),Finset.card_univ]
      exact pow_le_pow_right₀ (one_le_pow₀ hH) (by omega)
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => hlo _)

include hc hH hlo hhi in
theorem suffix_log_budget [∀ s, Fintype (I s)] (hs : 5 ≤ Fintype.card S)
    (hp : ∀ i, (p i).IsPrime) :
    (∑ i, Real.log (Ideal.absNorm (p i))) ≤
      Module.finrank ℚ K * (Real.log 4 * (Z / H^12)) := by
  have hZ : 0 ≤ Z := (Nat.cast_nonneg _).trans (hhi (fun s => Classical.arbitrary (I s)))
  exact prime_log_budget p hp hc (by positivity)
    (fun i => Nat.cast_pos.mp ((by positivity : 0 < H^3).trans_le (hlo i)))
    (label_norm_budget p hc hH hlo hhi hs)

end SarnakK.RecordFit
