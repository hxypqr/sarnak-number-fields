module

public import SarnakK.MixedKKaiRich

/-!
# Comparable ideal partners from the Type II Gram mass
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

def ManyPartners (e : Coordinates K) (N : ℕ) (W : 𝓞 K → ℂ) (I : IdlK) (v : ℝ) :=
  ∃ G ⊆ window K (ceilingNorm K N), saving N v * weight I < (G.card:ℝ) ∧
    ∀ J ∈ G, saving N v * weight I < weight J ∧ saving N v * weight J < weight I ∧
      saving N v < gramScale e N W I J

theorem gram_compare {e : Coordinates K} {W : 𝓞 K → ℂ} {I J : Ideal (𝓞 K)}
    {u v : ℝ} (hL : 0 < Real.log (N:ℝ))
    (hp : Packed e N) (hf : FewGenerators e N k)
    (hW : ∀ x ∈ centredBox e N, ‖W x‖ ≤ 1)
    (h : Real.log (N:ℝ)^(k+2) * saving N v ≤ saving N u / 5)
    (hi : I ≠ 0) (hg : saving N u < gramScale e N W I J) :
    saving N v * weight I < weight J := by
  have hb := gram_scale_one_side hL.le hp hf hW hi J
  apply lt_of_mul_lt_mul_left _ (pow_nonneg hL.le (k+2))
  rw [← mul_assoc]
  exact (mul_lt_mul_of_pos_right ((h.trans (by linarith [saving_pos N u])).trans_lt hg)
    (positive_weight hi)).trans_le hb

theorem many_partners (e : Coordinates K) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, ∀ W : 𝓞 K → ℂ, (∀ x ∈ centredBox e N, ‖W x‖ ≤ 1) →
      ∀ I : IdlK, I ≠ 0 → saving N u < gramRate e N W I → ManyPartners e N W I v := by
  obtain ⟨a,hua,hav⟩ := exists_between huv
  obtain ⟨b,hab,hbv⟩ := exists_between hav
  have ha := hu.trans hua
  have hb := ha.trans hab
  obtain ⟨k,hk⟩ := few_generators e
  filter_upwards [packed e,hk,harmonic_large K hu hua (k+2),
    saving_once ha hab (k+2),saving_gap ha hab,saving_gap hb hbv,saving_pow hb hbv 0 2,
    logN_tendsto.eventually (eventually_gt_atTop 0)] with
    N hp hf ht hc hg hg' hpow hl W hW I hi h
  let G := (window K (ceilingNorm K N)).filter (fun J => saving N a < gramScale e N W I J)
  have hG : saving N a < total G := ht _ (Finset.Subset.refl _) _
    (fun J hj => gram_scale_upper hl.le hp hf hW hi (mem_window.mp hj).1) h
  have hcomp : ∀ J ∈ G, saving N b * weight I < weight J ∧
      saving N b * weight J < weight I ∧ saving N a < gramScale e N W I J := by
    intro J hj
    obtain ⟨hj',hh⟩ := Finset.mem_filter.mp hj
    refine ⟨gram_compare hl hp hf hW hc hi hh,?_,hh⟩
    rw [gramScale_switch] at hh
    exact gram_compare hl hp hf hW hc (mem_window.mp hj').1 hh
  have hba : saving N b ≤ saving N a := hg.trans (by linarith [saving_pos N a])
  have hvb : saving N v ≤ saving N b := hg'.trans (by linarith [saving_pos N b])
  refine ⟨G,Finset.filter_subset _ _,?_,fun J hj => ?_⟩
  · rw [pow_zero,one_mul] at hpow
    have h₁ : saving N v ≤ saving N a * saving N b := by
      exact hpow.trans ((pow_le_pow_left₀ (by have := saving_pos N b; positivity)
        (show saving N b / 5 ≤ saving N b by linarith [saving_pos N b]) 2).trans
          ((sq _).le.trans (mul_le_mul_of_nonneg_right hba (saving_pos N b).le)))
    have hi' := positive_weight hi
    have hd := mul_pos (saving_pos N b) hi'
    refine (mul_le_mul_of_nonneg_right h₁ hi'.le).trans_lt ?_
    rw [mul_assoc]
    exact (mul_lt_mul_of_pos_right hG hd).trans_le
      (total_card hd (fun J hj => (hcomp J hj).1.le))
  obtain ⟨h₁,h₂,h₃⟩ := hcomp J hj
  exact ⟨(mul_le_mul_of_nonneg_right hvb (positive_weight hi).le).trans_lt h₁,
    (mul_le_mul_of_nonneg_right hvb (show 0 ≤ weight J from Nat.cast_nonneg _)).trans_lt h₂,
    (hvb.trans hba).trans_lt h₃⟩

end SarnakK.PrimeClasses.Kai.Vaughan
