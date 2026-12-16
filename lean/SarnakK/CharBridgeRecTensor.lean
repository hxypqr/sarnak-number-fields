module

public import SarnakK.CharBridgeRecPolar

/-! # Integer coordinate tensors and homogeneous reconstruction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

variable {j s : ℕ}

def axes (e : Coordinates K) (i : Fin dK) := e.symm (Pi.single i 1)

theorem axes_unit (e : Coordinates K) (i r : Fin dK) :
    (e (axes e i) r).natAbs ≤ 1 := by
  simp [axes,Pi.single_apply]
  split <;> simp

def mono (e : Coordinates K) (v : Fin j → Fin dK) (x : 𝓞 K) : ℤ := ∏ i, e x (v i)

def diag (e : Coordinates K) (a : (Fin j → Fin dK) → ℝ) (x : 𝓞 K) : ℝ :=
  ∑ v, a v * (mono e v x : ℝ)

theorem diag_tensor (e : Coordinates K) (M : Tensor (𝓞 K) j) (x : 𝓞 K) :
    M (fun _ => x) = diag e (fun v => M (axes e ∘ v)) x := by
  have hx : (∑ i, (e x i) • axes e i) = x := by
    apply e.injective
    funext i
    simp only [map_sum,map_zsmul,Finset.sum_apply,axes,AddEquiv.apply_symm_apply,
      Pi.smul_apply,Pi.single_apply,smul_ite,smul_zero]
    simp
  have hh := M.map_sum (fun (_ : Fin j) i => (e x i) • axes e i)
  simp only [hx] at hh
  rw [hh]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [M.map_smul_univ (fun i => e x (v i)) (fun i => axes e (v i)),zsmul_eq_mul,mul_comm]
  rfl

theorem mono_spans (e : Coordinates K) (v : Fin j → Fin dK) :
    (Terms.monomials e j).Spans (fun x => (mono e v x:ℝ)) := by
  have h (i : Fin j) : (Terms.monomials e 1).Spans (fun x => (e x (v i) : ℝ)) := by
    simpa only [Terms.monomials,Terms.powers,Terms.product,Terms.constant,Terms.affineTerms,
      one_mul] using (Terms.monomials e 1).term_value ((),some (v i))
  simpa [mono] using Terms.Spans.products (w := fun _ => 1)
    (f := fun i x => (e x (v i):ℝ)) Finset.univ h

theorem diag_form (e : Coordinates K) (a : (Fin j → Fin dK) → ℝ) :
    Form e j (diag e a) := by
  constructor
  · exact Terms.Spans.sums (f := fun v x => a v * (mono e v x : ℝ))
      Finset.univ fun v _ => (mono_spans e v).scalar _
  intro x n
  simp only [diag,mono,map_nsmul,Pi.smul_apply,Int.cast_prod]
  simp only [nsmul_eq_mul,
    Int.cast_mul,Int.cast_natCast,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem diag_denom (e : Coordinates K) {a : (Fin j → Fin dK) → ℝ} {D : ℕ}
    (h : ∀ v, Denom D (a v)) (x : 𝓞 K) : Denom D (diag e a x) := by
  choose n hn using h
  refine ⟨∑ v, n v * mono e v x,?_⟩
  simp only [diag,Finset.mul_sum,← mul_assoc,hn,Int.cast_sum,Int.cast_mul]

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport