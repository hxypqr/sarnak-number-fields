module

public import SarnakK.MixedKOutcome
public import SarnakK.MixedKLocal

/-!
# Pulling the two obstruction alternatives back to the original orbit

A relation on the corrected rows has an integral polynomial added
back to it and denominator equal to the original common dilation.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift OrdinaryLaw MarkGraph TwoStep Flatten

variable {e : Coordinates K} {r b s : ℕ} {Z P S : Finset (𝓞 K)} {G : Arcs Z P}
  {A : Stage e r} {B H D T : ℝ}
  {Q : 𝓞 K → (Fin (Module.finrank ℚ K) → ℝ) → Fin r → ℝ}
  {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}

def RowRelation (A : Stage e r) (S : Finset (𝓞 K)) (b : ℕ) (D : ℝ) : Prop :=
  ∃ w : Fin r → ℤ, w ≠ 0 ∧ (∀ i, |(w i:ℝ)| ≤ D) ∧ ∃ x ∈ S,
    Horizontal.Relation (A.d+A.d) (fun t => ∑ i, (w i:ℝ)*(A.g x t).1 i)
      (Metric.closedBall (rawTime e x) A.h) b D

theorem row_pullback {x : 𝓞 K} {w : Fin r → ℤ} (hx : x ∈ S)
    (hq : ∀ i, IntFn A.d (fun t => Q x t i)) (hle : B ≤ D)
    (h : Horizontal.Relation (A.d+A.d) (fun t =>
      ∑ i, (w i:ℝ)*((restrictStage (rowStage A b Q) S).g x t).1 i)
      (Metric.closedBall (rawTime e x) A.h) 1 B) :
    Horizontal.Relation (A.d+A.d) (fun t => ∑ i, (w i:ℝ)*(A.g x t).1 i)
      (Metric.closedBall (rawTime e x) A.h) b D := by
  obtain ⟨P,hp,h⟩ := h
  have hq' : IntFn (A.d+A.d) (fun t => ∑ i, (w i:ℝ)*Q x t i) :=
    IntFn.sum fun i => (IntFn.const A.d (w i)).mul (hq i)
  obtain ⟨R,hr,he⟩ := hq'
  refine ⟨P+R,(MvPolynomial.totalDegree_add ..).trans (max_le hp hr),?_⟩
  intro t ht
  have hv := h t ht
  simp only [restrictStage,ite_eq_left hx,rowStage,shiftPoint_fst,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Nat.cast_one,one_mul,mul_sub,Finset.sum_sub_distrib,
    show ∀ i, (w i:ℝ) * ((b:ℝ) * (A.g x t).1 i) = b * ((w i:ℝ) * (A.g x t).1 i)
      by intro i; ring,← Finset.mul_sum] at hv
  change |(b:ℝ)*(∑ i, (w i:ℝ)*(A.g x t).1 i) - intEval (P+R) t| ≤ D
  rw [intEval,map_add]
  unfold intEval at he
  rw [← he t,← sub_sub,sub_right_comm]
  exact hv.trans hle

theorem horizontal_pullback {m : ℕ}
    (hq : ∀ x ∈ S, ∀ i, IntFn A.d (fun t => Q x t i)) (hle : B ≤ D)
    (h : HorizontalCase (restrictStage (rowStage A b Q) S) S m B B) :
    RowRelation A S b D := by
  obtain ⟨w,hw,hbound,S',hs,hcard,h⟩ := h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  exact ⟨w,hw,fun i => (hbound i).trans hle,x,hs hx,
    row_pullback (hs hx) (hq _ (hs hx)) hle (h _ hx)⟩

theorem chart_pullback {X L C U : ℝ} {V₀ : Fin r → J → ℝ}
    (hL : 0 < L) (hX : 0 < X) (hT : chartCover e L ≤ X/A.h)
    (hU : chartCover e L ≤ U) (hU' : chartCover e L ≤ B)
    (hs : S.Nonempty) (hann : S ⊆ annulus K L X)
    (hq : ∀ x ∈ S, ∀ i, IntFn A.d (fun t => Q x t i))
    (hrow : RowChart (restrictStage (rowStage A b Q) S) V₀ S (X/A.h) U B)
    {w : Fin r → ℤ} (hw : w ≠ 0) (hb : ∀ i, |(w i:ℝ)| ≤ C)
    (htrans : ‖transposed V₀ w‖ ≤ C)
    (hle : C ≤ D) (hsize : r*C*B+Fintype.card J*C*B+1 ≤ D) :
    RowRelation A S b D := by
  let A' := restrictStage (rowStage A b Q) S
  obtain ⟨x,hx⟩ := hs
  refine ⟨w,hw,fun i => (hb i).trans hle,x,hx,row_pullback hx (hq _ hx) (le_refl D) ?_⟩
  refine ⟨0,by simp,?_⟩
  intro t ht
  rw [Metric.mem_closedBall,dist_eq_norm] at ht
  obtain ⟨u,hu,rfl⟩ := chart_cover e hL hX A.pos (hann hx) hT ht
  have he := hrow _ hx u (hu.trans hU)
  have he' (i : Fin r) : |1*(A'.g x (chartTime e x (X/A.h) u)).1 i-0-
      (0+pair (V₀ i) u)| ≤ B := by
    rw [one_mul,sub_zero,zero_add]
    exact (norm_le_pi_norm _ i).trans he
  have hh := HorizontalRows.row_error (a:=0) (q:=0) hb htrans (hu.trans hU') he'
  simpa only [Nat.cast_one,one_mul,map_zero,sub_zero,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,Int.floor_zero,Int.cast_zero,add_zero] using hh.trans hsize

end SarnakK.PrimeTransfer.ArchPeriod
