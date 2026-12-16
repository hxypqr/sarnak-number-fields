module

public import SarnakK.MixedKKaiStripSum

/-!
# Removing the common ideal norm from the Type II correlation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def gramDepth (e : Coordinates K) (N : ℕ) (J : IdlK) :=
  ⌊Real.log (N:ℝ) * boxSize e N / weight J⌋₊

variable {e : Coordinates K} {W : 𝓞 K → ℂ} {I J T D : Ideal (𝓞 K)}
  {a b u ε : 𝓞 K} {E U : Finset (𝓞 K)} {L : ℝ} {j : ℕ}

theorem gramDepth_bound (ha : Balanced L I T a) (hb : Balanced L J T b)
    (hc : GramCover e N a b T E U) (hp : Packed e N)
    {p : 𝓞 K × 𝓞 K} (h : p ∈ gramInputs e N a b T D E U) :
    D.absNorm ≤ gramDepth e N J := by
  have hy := (Finset.mem_product.mp (gramPoint_mem ha hb hc h).1).2
  obtain ⟨hy,hn,he⟩ := Finset.mem_filter.mp hy
  have hC : D*J ≠ 0 := he ▸ mt Ideal.span_singleton_eq_bot.mp hn
  have h₁ : (1:ℝ) ≤ (multiples e N (D*J)).card :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨hy,hn,he.symm.dvd⟩⟩)
  have h₂ := (le_div_iff₀ (positive_weight hC)).mp (h₁.trans (hp _ hC))
  apply Nat.le_floor
  rw [le_div_iff₀ (positive_weight hb.ne_zero)]
  simpa only [one_mul,weight,map_mul,Nat.cast_mul] using h₂

theorem weight_slices (ha : Balanced L I T a) (hb : Balanced L J T b)
    (hc : GramCover e N a b T E U) (hp : Packed e N) (D : IdlK) :
    (weight D:ℂ) * (∑ p ∈ gramInputs e N a b T D E U, gramWord T.absNorm W a b p.1 p.2) =
      ∑ j ∈ Finset.range (gramDepth e N J), if j < D.absNorm then
        ∑ p ∈ gramInputs e N a b T D E U, gramWord T.absNorm W a b p.1 p.2 else 0 := by
  by_cases h : (gramInputs e N a b T D E U).Nonempty
  · obtain ⟨p,hp'⟩ := h
    have hd := gramDepth_bound ha hb hc hp hp'
    rw [← Finset.sum_filter]
    have he : (Finset.range (gramDepth e N J)).filter (fun j => j < D.absNorm) =
        Finset.range D.absNorm := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,weight,Complex.ofReal_natCast]
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  simp

theorem unweight (ha : Balanced L I T a) (hb : Balanced L J T b)
    (hc : GramCover e N a b T E U) (hp : Packed e N)
    (h : ∀ x ∈ centredBox e N, (Ideal.span {x}).absNorm ≤ ceilingNorm K N)
    (hi : splitAt K N < I.absNorm) (hj : splitAt K N < J.absNorm) :
    gram e N W I J = ∑ j ∈ Finset.range (gramDepth e N J),
      ∑ ε ∈ E, stripSum e N W a b T U (max (splitAt K N) j) ε := by
  rw [gram_expansion ha hb hc hi hj W]
  simp_rw [weight_slices ha hb hc hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← strip_sum ha h,← Finset.sum_filter,Finset.filter_filter,highWindow]
  simp only [max_lt_iff]

end SarnakK.PrimeClasses.Kai.Vaughan
