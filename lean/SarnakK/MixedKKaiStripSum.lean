module

public import SarnakK.MixedKKaiStrip

/-!
# Summation over all common ideals above a fixed norm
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

def stripSum (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (a b : 𝓞 K) (T : IdlK)
    (U : Finset (𝓞 K)) (j : ℕ) (ε : 𝓞 K) : ℂ :=
  ∑ u ∈ gramStrip e N a (ε*b) T j U, gramWord T.absNorm W a b ε u

def highWindow (K : Type) [Field K] [NumberField K] (N j : ℕ) :=
  (window K (ceilingNorm K N)).filter fun D => j < D.absNorm

variable {e : Coordinates K} {W : 𝓞 K → ℂ} {I J T D : Ideal (𝓞 K)}
  {a b u ε : 𝓞 K} {E U : Finset (𝓞 K)} {L : ℝ} {j : ℕ}

theorem strip_union (ha : Balanced L I T a)
    (h : ∀ x ∈ centredBox e N, (Ideal.span {x}).absNorm ≤ ceilingNorm K N) :
    (highWindow K N j).biUnion (fun D => gramInputs e N a b T D E U) =
      (E ×ˢ U).filter fun p => p.2 ∈ gramStrip e N a (p.1*b) T j U := by
  ext p
  constructor
  · intro hp
    obtain ⟨D,hd,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨he,_,hc,hx,hy⟩ := Finset.mem_filter.mp hp
    have hj := (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨he,Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp he).2,hc.admissible ha.pos hj,hx,hy⟩⟩
  intro hp
  obtain ⟨he,hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,hu,hx,hy⟩ := Finset.mem_filter.mp hp
  obtain ⟨D,hc,hj⟩ := hu.exists_factor
  obtain ⟨_,hn,heq⟩ := ha.reconstruct hu.nonzero hc
  have hw : Ideal.span {quot T.absNorm (a*p.2)} ∈ window K (ceilingNorm K N) :=
    mem_window.mpr ⟨mt Ideal.span_singleton_eq_bot.mp hn,h _ hx⟩
  have hd : D ∈ window K (ceilingNorm K N) := window_dvd hw ⟨I,heq.symm.trans (mul_comm ..)⟩
  exact Finset.mem_biUnion.mpr ⟨D,Finset.mem_filter.mpr ⟨hd,hj⟩,
    Finset.mem_filter.mpr ⟨he,hu.nonzero,hc,hx,hy⟩⟩

theorem strip_sum (ha : Balanced L I T a)
    (h : ∀ x ∈ centredBox e N, (Ideal.span {x}).absNorm ≤ ceilingNorm K N) :
    (∑ D ∈ highWindow K N j,
      ∑ p ∈ gramInputs e N a b T D E U, gramWord T.absNorm W a b p.1 p.2) =
      ∑ ε ∈ E, stripSum e N W a b T U j ε := by
  rw [← Finset.sum_biUnion,strip_union ha h,Finset.sum_filter,Finset.sum_product]
  · refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← Finset.sum_filter]
    have hs : U.filter (fun u => (ε,u).2 ∈ gramStrip e N a ((ε,u).1*b) T j U) =
        gramStrip e N a (ε*b) T j U := by
      ext u
      simp only [gramStrip,Finset.mem_filter,and_self_left]
    rw [hs]
    rfl
  intro D _ D' _ hd
  refine Finset.disjoint_left.mpr fun p hp hp' => hd ?_
  exact common.unique ha.pos (Finset.mem_filter.mp hp).2.2.1
    (Finset.mem_filter.mp hp').2.2.1

end SarnakK.PrimeClasses.Kai.Vaughan
