module

public import SarnakK.DetectKCutWeight

/-! # The effective degree of a linear functional on a weighted plane -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Short
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B C : ℕ} {k : I → ℤ}
    {V : Submodule ℝ (I → ℝ)}


variable {w : I → ℕ} {s d : ℕ}

theorem plane.weight (h : plane B V) (hr : Fintype.card I ≤ r) (hb : 2 ≤ B)
    (hw : ∀ i, 0 < w i) (hs : 0 < s) (hk : ¬V ≤ LinearMap.ker (form k)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ s ∧
      (∀ l, d < l → l ≤ s → V ⊓ Short.low w l ≤ LinearMap.ker (form k)) ∧
      ∃ v, size (B^((r+5)^r)) v ∧ row v ∈ V ∧ starts w d (row v) ∧ pairing k v ≠ 0 := by
  let D := (Finset.Icc 1 s).filter fun i => ¬V ⊓ Short.low w i ≤ LinearMap.ker (form k)
  have hD : D.Nonempty := by
    refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hs⟩,?_⟩⟩
    intro he
    apply hk
    intro x hx
    exact he ⟨hx,mem_low.mpr (fun i hi => ((hw i).not_ge (by omega)).elim)⟩
  let d := D.max' hD
  obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp (D.max'_mem hD)
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hd
  obtain ⟨v,hv,hv',ht⟩ := (h.low hr hb w d).active hd'
  refine ⟨d,h₁,h₂,?_,v,hv,hv'.1,mem_low.mp hv'.2,ht⟩
  intro l hl hl'
  by_contra hn
  have hi : l ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hl'⟩,hn⟩
  exact hl.not_ge (Finset.le_max' _ _ hi)

open Lifting.Transport
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {u : 𝓞 K → I → ℝ}

omit [Fintype I] [NumberField K] in
theorem part_mem (hv : ∀ t, u t ∈ V) (s j : ℕ) (x : 𝓞 K) :
    (fun i => part s j (fun t => u t i) x) ∈ V := by
  have he : (fun i => part s j (fun t => u t i) x) =
      ∑ n ∈ Finset.range (s+1), (Interpolation.gridWeight s j n:ℝ) • u ((n+1) • x) := by
    funext i
    simp only [part_eval,blend,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact Submodule.sum_mem V fun _ _ => V.smul_mem _ (hv _)

omit [NumberField K] in
theorem part_row (k : I → ℤ) (s j : ℕ) (x : 𝓞 K) :
    part s j (fun t => form k (u t)) x =
      form k (fun i => part s j (fun t => u t i) x) := by
  change part s j (fun t => ∑ i, (k i:ℝ)*u t i) x =
    ∑ i, (k i:ℝ) * part s j (fun t => u t i) x
  simp only [part_eval,blend,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem degree (hu : ∀ i, (Terms.monomials e (w i)).Spans (fun t => u t i))
    (hv : ∀ t, u t ∈ V) (hw : ∀ i, w i ≤ s)
    (hk : ∀ l, d < l → l ≤ s → V ⊓ Short.low w l ≤ LinearMap.ker (form k)) :
    (Terms.monomials e d).Spans (fun t => form k (u t)) := by
  have hs : (Terms.monomials e s).Spans (fun t => form k (u t)) :=
    Terms.Spans.sums (f := fun i t => (k i:ℝ)*u t i) Finset.univ
      (fun i _ => ((hu i).raise (hw i)).scalar _)
  refine truncate_degree hs ?_
  intro l hl
  by_cases hl' : l ≤ s
  · funext x
    rw [part_row]
    apply hk l hl hl'
    refine ⟨part_mem hv s l x,mem_low.mpr ?_⟩
    intro i hi
    dsimp only
    rw [part_vanish (hu i) (hw i) hi,Pi.zero_apply]
  exact part_vanish hs le_rfl (by omega)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Short
