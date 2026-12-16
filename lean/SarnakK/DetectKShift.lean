module

public import SarnakK.DetectKVinogradov
public import SarnakK.DetectKBoundary
public import SarnakK.RowSignMultiplication

/-! # Cube translation estimates in each fixed lattice direction -/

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


def mean (e : Coordinates K) (L : ℕ) (f : 𝓞 K → ℂ) :=
  𝔼 z : Fin dK → Fin L, f (e.symm (gridPoint z))

def Translation (e : Coordinates K) (x : 𝓞 K) (C : ℕ) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ f : 𝓞 K → ℂ, (∀ t, ‖f t‖ ≤ 1) →
    ‖mean e L (fun t => f (t+x)) - mean e L f‖ ≤ (C:ℝ)/L

variable {C D : ℕ} {x y : 𝓞 K}

theorem Translation.zero (e : Coordinates K) : Translation e 0 0 := by
  intro L _ f _
  simp

theorem Translation.add (hx : Translation e x C) (hy : Translation e y D) :
    Translation e (x+y) (C+D) := by
  intro L hL f hf
  have h := hy L hL (fun t => f (t+x)) (fun _ => hf _)
  simp only [add_right_comm _ y x,add_assoc] at h
  rw [Nat.cast_add,add_div,add_comm ((C:ℝ)/L)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h (hx L hL f hf))

theorem Translation.neg (hx : Translation e x C) : Translation e (-x) C := by
  intro L hL f hf
  have h := hx L hL (fun t => f (t+ -x)) (fun _ => hf _)
  rw [norm_sub_rev]
  simpa using h

theorem Translation.nsmul (hx : Translation e x C) (n : ℕ) : Translation e (n • x) (n*C) := by
  induction n with
  | zero => simpa using Translation.zero e
  | succ n ih => rw [succ_nsmul,Nat.succ_mul]; exact ih.add hx

theorem Translation.zsmul (hx : Translation e x C) (n : ℤ) :
    Translation e (n • x) (n.natAbs*C) := by
  cases n with
  | ofNat n => simpa using hx.nsmul n
  | negSucc n => simpa only [Int.negSucc_eq,← Int.natCast_succ,neg_smul,natCast_zsmul,Int.natAbs_neg,Int.natAbs_natCast] using (hx.nsmul (n+1)).neg

theorem Translation.basis (e : Coordinates K) (i : Fin dK) :
    Translation e (timeBasis e i) 2 := by
  intro L hL f hf
  simpa only [Function.comp_apply,map_add,mean,timeBasis,Nat.cast_ofNat] using
    boundary hL (f ∘ e.symm) (fun _ => hf _) i

theorem translation (e : Coordinates K) (x : 𝓞 K) :
    Translation e x (∑ i, (e x i).natAbs*2) := by
  have aux (S : Finset (Fin dK)) :
      Translation e (∑ i ∈ S, (e x i) • timeBasis e i) (∑ i ∈ S, (e x i).natAbs*2) := by
    induction S using Finset.induction_on with
    | empty => simpa using Translation.zero e
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj]
      exact ((Translation.basis e j).zsmul _).add ih
  simpa only [SimLift.time_decomp] using aux Finset.univ

end SarnakK.PrimeTransfer.MarkWave.Weyl
