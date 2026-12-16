module

public import SarnakK.RowSignStep

/-!
# Repeated simultaneous lifting on adaptively shrinking cores
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open TwoStep
open ColourMatrix (column)
variable {r d : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "Zr" => (Fin r → ℤ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

variable {e : Coordinates K}

variable {I P : Finset (𝓞 K)}

open Overlap

abbrev inside (G : Arcs I P) (S : Finset (𝓞 K)) := induced G (fun a => a.1.val) S

def Symmetric (G : Arcs I P) : Prop := ∀ a b, (a,b) ∈ G → (b,a) ∈ G

variable {A : Stage e r} {G H G₀ : Arcs I P} {marks : 𝓞 K → Finset ℕ}
    {c : ↥P} {S : 𝓞 K → Finset (↥I × ↥P)} {T T' : ℝ} {k k' : ℕ}
    {W : EdgeBook e r I P}

omit [NumberField K] in
theorem Symmetric.inside (h : Symmetric G) (S : Finset (𝓞 K)) : Symmetric (inside G S) := by
  intro a b hab
  obtain ⟨hm,ha,hb⟩ := Finset.mem_filter.mp hab
  exact Finset.mem_filter.mpr ⟨h a b hm,hb,ha⟩

omit [NumberField K] in
theorem Symmetric.sdiff (h : Symmetric G) (h' : Symmetric H) : Symmetric (G \ H) := by
  intro a b hab
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hab
  exact Finset.mem_sdiff.mpr ⟨h a b hm,fun hm' => hn (h' b a hm')⟩

theorem Success.restrict {n : ℕ} (s : Success W A G T k n) (h : H ⊆ G) :
    Nonempty (Success W A H T k n) :=
  ⟨s.primes,s.length,s.labels,s.nonzero,s.τ,s.degree,s.zero,fun t ht => s.valid t (h ht)⟩

/- One step only pays for the deleted internal edges, even though the
core may shrink. The next comparison family is restricted afterwards. -/
omit [NumberField K] in
theorem external_step (core : Arcs I P → Finset (𝓞 K))
    (hm : ∀ G H, H ⊆ G → core H ⊆ core G) (hg : Symmetric G)
    (hh : Symmetric H) (hs : G ⊆ G₀) :
    ∃ F ⊆ G₀, Symmetric F ∧ inside F (core F) ⊆ H ∧
      (G₀ \ F).card ≤ (G₀ \ G).card + (inside G (core G) \ H).card := by
  let X := inside G (core G) \ H
  let F := G \ X
  have hf : F ⊆ G := Finset.sdiff_subset
  refine ⟨F,Finset.Subset.trans hf hs,hg.sdiff ((hg.inside _).sdiff hh),?_,?_⟩
  · intro t ht
    obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp ht
    obtain ⟨h₄,h₅⟩ := Finset.mem_sdiff.mp h₁
    by_contra hn
    exact h₅ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨h₄,hm G F hf h₂,hm G F hf h₃⟩,hn⟩)
  refine le_trans (Finset.card_le_card (show G₀ \ F ⊆ (G₀ \ G) ∪ X from ?_))
    (Finset.card_union_le _ _)
  intro t ht
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp ht
  by_cases ht' : t ∈ X
  · exact Finset.mem_union_right _ ht'
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
    ⟨h₁,fun h => h₂ (Finset.mem_sdiff.mpr ⟨h,ht'⟩)⟩)

set_option maxHeartbeats 1600000 in
theorem EdgeBook.Valid.iterate (h : W.Valid A G₀ T k)
    (core : Arcs I P → Finset (𝓞 K))
    (hm : ∀ G H, H ⊆ G → core H ⊆ core G) (hg : Symmetric G₀)
    (hS : Safe A P marks T' k') (ht : T ≤ T') (hk : k ≤ k')
    (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hchoose : ∀ G ⊆ G₀, Symmetric G → ((G₀ \ G).card:ℝ) ≤ (n:ℝ)*δ →
      ∀ M : 𝓞 K, ∀ hM : M ≠ 0, ∀ τ : 𝓞 K → Poly,
      OnGraph (A.correct M hM τ) (inside G (core G)) T k →
      ∃ H : Arcs I P, Symmetric H ∧ ((inside G (core G) \ H).card:ℝ) ≤ δ ∧
        ∃ c S, LiftChoice (A.correct M hM τ) (inside G (core G)) H marks c S T' k') :
    ∃ G ⊆ G₀, Symmetric G ∧ ((G₀ \ G).card:ℝ) ≤ (n:ℝ)*δ ∧
      Nonempty (Success W A (inside G (core G)) T k n) := by
  suffices hh : ∀ j ≤ n, ∃ G ⊆ G₀, Symmetric G ∧ ((G₀ \ G).card:ℝ) ≤ (j:ℝ)*δ ∧
      Nonempty (Success W A (inside G (core G)) T k j) from hh n le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨s⟩ := h.start
    exact ⟨G₀,Finset.Subset.refl _,hg,by simp,s.restrict (Finset.filter_subset _ _)⟩
  | succ j ih =>
    intro hj
    obtain ⟨G,hs,hsym,hcost,⟨s⟩⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨H,hh,hd,c,S,hc⟩ := hchoose G hs hsym
      (hcost.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le hj) hδ))
      s.primes.prod s.nonzero s.τ (s.valid.onGraph le_rfl le_rfl)
    obtain ⟨s'⟩ := s.advance hc hS ht hk
    obtain ⟨F,hf,hf',hsub,hbound⟩ := external_step core hm hsym hh hs
    refine ⟨F,hf,hf',?_,s'.restrict hsub⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (Nat.cast_le.mpr hbound).trans (by rw [Nat.cast_add]; exact add_le_add hcost hd)

end SarnakK.SimLift
