module

public import SarnakK.SignBridgeGraphNames
public import SarnakK.SignBridgeGraphWords
public import SarnakK.LatticeMean

/-!
# Encoding a bounded multiplier of window-dependent period
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev ColourMatrix

variable {e : Coordinates K} {p : Presentation} {M : Realization p} {s r D h : ℕ}

abbrev Moduli (D : ℕ) := ↥(Finset.Icc 1 D)

set_option maxHeartbeats 1000000 in
theorem periodic_names (K : Type) [Field K] [NumberField K] {D b : ℕ} (hD : 1 ≤ D)
    (ht : UnitNames ℂ D 9 b) :
    ∃ (U : Type) (_ : Fintype U), Fintype.card U ≤ D^(1+b*D^Module.finrank ℚ K) ∧
      ∃ q : ↥(periodic K D) → U, ∀ f g, q f = q g →
        ∀ x, ‖f.val x - g.val x‖ ≤ 2*((D:ℝ)^9)⁻¹ := by
  obtain ⟨t,hcard,_,q,hq⟩ := ht
  let _ (d : Moduli D) : Fintype (labelRing K d.val) :=
    @Fintype.ofFinite _ (modRing_finite K (Finset.mem_Icc.mp d.property).1)
  let U := Σ d : Moduli D, labelRing K d.val → ↥t
  let read (j : U) (x : 𝓞 K) := (j.2 (reduceLabel K j.1.val x)).val
  have hn (f : ↥(periodic K D)) : ∃ j : U, ∀ x, ‖f.val x - read j x‖ ≤ ((D:ℝ)^9)⁻¹ := by
    obtain ⟨hu,d,hd,hle,hf⟩ := f.property
    let a : Moduli D := ⟨d,Finset.mem_Icc.mpr ⟨hd,hle⟩⟩
    choose lift hl using (Ideal.Quotient.mk_surjective (I := Ideal.span {(d : 𝓞 K)}))
    refine ⟨⟨a,fun c => q (f.val (lift c))⟩,fun x => ?_⟩
    have he := hf x (lift (reduceLabel K d x)) (hl _).symm
    change ‖f.val x - (q (f.val (lift (reduceLabel K d x)))).val‖ ≤ _
    rw [← he]
    exact hq _ (hu x)
  choose n h using hn
  refine ⟨U,inferInstance,?_,n,?_⟩
  · unfold U
    rw [Fintype.card_sigma,pow_add,pow_one]
    have hn' : Fintype.card (Moduli D) = D := by
      simp [Moduli,Nat.card_Icc]
    refine (Finset.sum_le_sum (g := fun _ => D^(b*D^Module.finrank ℚ K)) ?_).trans_eq ?_
    · intro d _
      rw [Fintype.card_fun,Fintype.card_coe]
      change t.card ^ Fintype.card (ModRing K d.val) ≤ _
      rw [card_modRing,pow_mul]
      exact (Nat.pow_le_pow_left hcard _).trans (Nat.pow_le_pow_right (one_le_pow₀ hD)
        (Nat.pow_le_pow_left (Finset.mem_Icc.mp d.property).2 _))
    rw [Finset.sum_const,Finset.card_univ,hn',smul_eq_mul]
  intro f g he x
  have hg := h g x
  rw [← he,norm_sub_rev] at hg
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (read (n f) x) _).trans (add_le_add (h f x) hg)

end SarnakK.PrimeTransfer.MarkGraph
