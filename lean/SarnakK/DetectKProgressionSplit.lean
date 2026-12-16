module

public import SarnakK.DetectKShiftSplit

/-! # Weyl factorization from a signal on one arbitrary affine subcube -/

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


def ShiftFamily (e : Coordinates K) (d : ℕ) (S : Finset ℕ) :=
  ∃ E : ℕ, ∀ M L : ℕ, 2 ≤ M → M^E ≤ L → ∀ f : 𝓞 K → ℝ,
    (Terms.monomials e d).Spans f →
    ∀ a : 𝓞 K, ‖rawTime e a‖ ≤ L → ∀ q N : ℕ, 0 < q → q ≤ M → 0 < N → L ≤ M*N →
    Large e N M (f ∘ site a q) → Split e d L (M^E) (∑ j ∈ S, shiftedPart d j q a f)

theorem ShiftFamily.all (e : Coordinates K) {d : ℕ} (S : Finset ℕ)
    (hs : ∀ j ∈ S, 0 < j ∧ j ≤ d) : ShiftFamily e d S := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,?_⟩
    intro M L _ _ f _ a _ q N _ _ _ _ _
    rw [Finset.sum_empty,pow_zero]
    exact Split.zero e d L
  | @insert j S hj ih =>
    obtain ⟨h₀,h₁⟩ := hs j (Finset.mem_insert_self _ _)
    obtain ⟨I,hI⟩ := coefficients e d (points e j)
    obtain ⟨J,hJ⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    have hc := Cost.param.pow (I+1)
    have ha := Cost.param.pow J
    have hb := Cost.shift e j hc
    obtain ⟨E,hE⟩ := (hc.add ha).add ((hb.mul ha).add (hb.add ha))
    refine ⟨E,?_⟩
    intro M L hM hL f hf a ha' q N hq hq' hN hn hh
    specialize hE M hM
    dsimp only at hE
    have hm : 0 < M := by omega
    have h₂ : M^(I+1) ≤ M*N := (by omega : M^(I+1) ≤ L).trans hn
    rw [pow_succ'] at h₂
    have ht := hI M N hM (Nat.le_of_mul_le_mul_left h₂ hm) _ (site_span hf a q) hh
    have h₃ : M ≤ M^(I+1) := Nat.le_self_pow (by omega) _
    have h₄ := shift_split h₁ hf ha' hq (hq'.trans h₃)
      (by omega) hN (hn.trans (Nat.mul_le_mul_right N h₃))
      (fun t ht' => (ht t ht' j h₀ h₁).mono (Nat.pow_le_pow_right hm (Nat.le_succ I)))
    have h₅ := hJ M L hM (by omega) f hf a ha' q N hq hq' hN hn hh
    rw [Finset.sum_insert hj]
    exact (h₄.add h₅).mono (by omega)

theorem progression_split (e : Coordinates K) (d : ℕ) :
    ∃ E : ℕ, ∀ M L : ℕ, 2 ≤ M → M^E ≤ L → ∀ f : 𝓞 K → ℝ,
      (Terms.monomials e d).Spans f → Progression e L M f → Split e d L (M^E) f := by
  let S := (Finset.range (d+1)).erase 0
  have hs (j) (hj : j ∈ S) : 0 < j ∧ j ≤ d := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hj
    have := Finset.mem_range.mp h₂
    omega
  obtain ⟨E,hE⟩ := ShiftFamily.all e S hs
  refine ⟨E,?_⟩
  rintro M L hM hL f hf ⟨a,ha,q,N,hq,hq',hN,hn,hh⟩
  obtain ⟨p,hp,hp',R,hR,hz,hr,ht⟩ := hE M L hM hL f hf a ha q N hq hq' hN hn hh
  have he := shifted_recover hf a hq
  rw [← Finset.add_sum_erase _ (shiftedPart d · q a f) (Finset.mem_range.mpr (Nat.succ_pos d))] at he
  refine ⟨p,hp,hp',R,hR,hz,hr,?_⟩
  intro x y hx hy
  rw [← he,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,Pi.add_apply,shifted_constant hf a q x y]
  convert ht x y hx hy using 3
  rw [Pi.sub_apply,Pi.sub_apply]
  unfold S
  ring

theorem progression_uniform (e : Coordinates K) (s : ℕ) :
    ∃ E : ℕ, 0 < E ∧ ∀ M L : ℕ, 2 ≤ M → M^E ≤ L → ∀ d ≤ s, ∀ f : 𝓞 K → ℝ,
      (Terms.monomials e d).Spans f → Progression e L M f → Split e d L (M^E) f := by
  choose D hD using progression_split e
  let E := (Finset.range (s+1)).sup D+1
  refine ⟨E,Nat.succ_pos _,?_⟩
  intro M L hM hL d hd f hf hp
  have hh := Finset.le_sup (f := D) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
  have ht : M^D d ≤ M^E := Nat.pow_le_pow_right (by omega) (hh.trans (Nat.le_succ _))
  exact (hD d M L hM (ht.trans hL) f hf hp).mono ht

end SarnakK.PrimeTransfer.MarkWave.Weyl
