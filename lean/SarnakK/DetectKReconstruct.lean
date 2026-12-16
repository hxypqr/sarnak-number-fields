module

public import SarnakK.DetectKSharp

/-! # Reconstruction from a fixed finite set of directional coefficients -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}

open AddCircle Vertical
open scoped ComplexConjugate

variable {M H W : ℕ} {ε : ℝ}

variable {D : ℕ} {g : 𝓞 K → ℝ}

def samples (e : Coordinates K) (d : ℕ) : Finset (𝓞 K) :=
  (Finset.range d).biUnion fun i => points e (i+1)

def System (e : Coordinates K) (d L B : ℕ) (ε : ℝ) (f : 𝓞 K → ℝ) :=
  ∀ x ∈ samples e d, ∀ j, 0 < j → j ≤ d → Tight L j B ε (part d j f x)

theorem sharp_sum (e : Coordinates K) (d : ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ S, i < d) :
    ∃ E : ℕ, ∀ B L : ℕ, 2 ≤ B → 0 < L → ∀ ε : ℝ, 0 ≤ ε →
      ∀ f : 𝓞 K → ℝ, (Terms.monomials e d).Spans f → System e d L B ε f →
      Sharp e d L (B^E) ε (∑ i ∈ S, part d (i+1) f) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,?_⟩
    intro B L _ _ ε he f _ _
    rw [pow_zero,Finset.sum_empty]
    refine ⟨1,one_pos,le_rfl,0,Terms.monomial_constant _ _ _,rfl,?_,?_⟩
    · intro m x y _
      exact Cong.zero
    intro x y _ _
    simp
    positivity
  | @insert i S hi ih =>
    have hi' := h i (Finset.mem_insert_self _ _)
    obtain ⟨I,hI⟩ := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    have hu := Cost.split e (i+1) Cost.param
    have hv := Cost.param.pow I
    obtain ⟨E,hE⟩ := (hu.mul hv).add (hu.add hv)
    refine ⟨E,?_⟩
    intro B L hB hL ε he f hf hs
    have hc (t : 𝓞 K) (ht : t ∈ points e (i+1)) :
        Tight L (i+1) B ε (part d (i+1) f t) :=
      hs t (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi',ht⟩) _ (Nat.succ_pos _) hi'
    rw [Finset.sum_insert hi]
    exact ((sharp_form (Nat.succ_pos _) hi' (part_form hf _) he hL hc).add
      (hI B L hB hL ε he f hf hs) he).mono (hE B hB) he

theorem reconstruct (e : Coordinates K) (d : ℕ) :
    ∃ E : ℕ, ∀ B L : ℕ, 2 ≤ B → 0 < L → ∀ ε : ℝ, 0 ≤ ε →
      ∀ f : 𝓞 K → ℝ, (Terms.monomials e d).Spans f → System e d L B ε f →
      Sharp e d L (B^E) ε f := by
  obtain ⟨E,hE⟩ := sharp_sum e d (Finset.range d) (fun _ hi => Finset.mem_range.mp hi)
  refine ⟨E,?_⟩
  intro B L hB hL ε hε f hf hm
  obtain ⟨q,hq,hq',R,hR,hz,hr,hs⟩ := hE B L hB hL ε hε f hf hm
  have he := parts_recover hf
  rw [Finset.sum_range_succ'] at he
  refine ⟨q,hq,hq',R,hR,hz,hr,?_⟩
  intro x y hx hy
  rw [← he,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,Pi.add_apply,
    (part_form hf 0).constant x,(part_form hf 0).constant y]
  convert hs x y hx hy using 3
  rw [Pi.sub_apply,Pi.sub_apply]
  ring

end SarnakK.PrimeTransfer.MarkWave.Weyl
