module

public import SarnakK.DetectKSplit

/-! # Simultaneous decomposition over a fixed set of positive degrees -/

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


theorem Cost.split (e : Coordinates K) (j : ℕ) {u : ℕ → ℕ} (hu : Cost u) :
    Cost (fun M => splitCost e j (u M)) :=
  ((hu.pow (points e j).card).mul (Cost.const j.factorial)).add
    ((Cost.const (dK^j)).mul ((Cost.const (j*2^j)).mul
      ((Cost.const (2^j)).mul (hu.pow ((points e j).card+1)))))

def Family (e : Coordinates K) (d : ℕ) (F : (𝓞 K → ℝ) → 𝓞 K → ℝ) :=
  ∃ E : ℕ, ∀ M L : ℕ, 2 ≤ M → M^E ≤ L → ∀ f : 𝓞 K → ℝ,
    (Terms.monomials e d).Spans f → Large e L M f → Split e d L (M^E) (F f)

theorem Family.zero (e : Coordinates K) (d : ℕ) : Family e d (fun _ => 0) :=
  ⟨0,fun M L _ _ _ _ _ => by rw [pow_zero]; exact Split.zero e d L⟩

theorem Family.add {F G : (𝓞 K → ℝ) → 𝓞 K → ℝ} (hF : Family e d F) (hG : Family e d G) :
    Family e d (fun f => F f+G f) := by
  obtain ⟨I,hI⟩ := hF
  obtain ⟨J,hJ⟩ := hG
  have h := Cost.param.pow I
  have h' := Cost.param.pow J
  obtain ⟨E,hE⟩ := (h.mul h').add (h.add h')
  refine ⟨E,?_⟩
  intro M L hM hL f hf hm
  specialize hE M hM
  dsimp only at hE
  have h₁ := hI M L hM (by omega) f hf hm
  have h₂ := hJ M L hM (by omega) f hf hm
  exact (h₁.add h₂).mono hE

theorem Family.component (hj : 0 < j) (hj' : j ≤ d) (h : ∀ x, Direction e d j x) :
    Family e d (part d j) := by
  obtain ⟨I,hI⟩ := uniform (points e j) (fun _ => j) id (fun x _ => h x)
  have hc := Cost.param.pow I
  obtain ⟨E,hE⟩ := hc.add (Cost.split e j hc)
  refine ⟨E,?_⟩
  intro M L hM hL f hf hm
  specialize hE M hM
  dsimp only at hE
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  exact (split_form hj hj' (part_form hf j) hl
    (hI M L hM (by omega) f hf hm)).mono (by omega)

theorem Family.sum {I : Type} (S : Finset I) (k : I → ℕ)
    (h : ∀ i ∈ S, 0 < k i ∧ k i ≤ d ∧ ∀ x, Direction e d (k i) x) :
    Family e d (fun f => ∑ i ∈ S, part d (k i) f) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Family.zero e d
  | @insert i S hi ih =>
    obtain ⟨hj,hj',hk⟩ := h i (Finset.mem_insert_self _ _)
    have h' := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    simpa only [Finset.sum_insert hi] using (Family.component hj hj' hk).add h'

def upper (d : ℕ) (f : 𝓞 K → ℝ) := ∑ i ∈ Finset.range d, part (d+1) (i+2) f

theorem All.family (ih : All e d) : Family e (d+1) (upper d) := by
  apply Family.sum
  intro i hi
  have := Finset.mem_range.mp hi
  exact ⟨by omega,by omega,ih.higher (by omega) (by omega)⟩

theorem upper_eq (hf : (Terms.monomials e (d+1)).Spans f) (t : 𝓞 K) :
    f t = upper d f t + part (d+1) 1 f t + part (d+1) 0 f t := by
  have he := parts_recover hf
  rw [Finset.sum_range_succ',Finset.sum_range_succ'] at he
  exact congrFun he.symm t

end SarnakK.PrimeTransfer.MarkWave.Weyl
