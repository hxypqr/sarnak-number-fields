module

public import SarnakK.MarkWaveFlagCentral

/-!
# Central character factorization implies the flag detection theorem
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw LiftScale
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {s : ℕ}

theorem central_budget {u : ℕ → ℕ} (s : ℕ) (hu : TowerBound u) :
    ∃ M : ℕ → ℕ, TowerBound M ∧ ∀ n, 11 ≤ M n ∧ u n ≤ M n ∧ height (u n) ≤ M n ∧
      gain (u n) ≤ M n ∧ ∀ k ≤ u n, u n * shiftCost k s k * k ≤ M n := by
  let T n := Finset.range (u n + 1)
  have ht (n) : (T n).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  choose i hi hm using fun n => Finset.exists_max_image (T n)
    (fun k => u n * shiftCost k s k * k) (ht n)
  have hh : TowerBound i := hu.mono fun n => Nat.le_of_lt_succ (Finset.mem_range.mp (hi n))
  have hc := (hu.mul (shiftCost_tower hh (TowerBound.const s) hh)).mul hh
  refine ⟨_,((((TowerBound.const 11).add hu).add (height_tower hu)).add
    (gain_tower hu)).add hc,fun n => ?_⟩
  refine ⟨by omega,by omega,by omega,by omega,fun k hk => ?_⟩
  exact (hm n k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (Nat.le_add_left _ _)

set_option maxHeartbeats 600000 in
theorem CentralEstimate.lie (h : CentralEstimate e s) : Lifting.Bundle.Flag.LieDetection e s := by
  obtain ⟨D,hD,_,h⟩ := h
  intro u hu hu'
  obtain ⟨M,hM,hb⟩ := central_budget s hu
  let B n := (M n)^(D (u n))
  have hB : TowerBound B := variable_power hM (hD u hu)
  refine ⟨B,B,_,hB,hB,(hu.mul hB).add hB,?_⟩
  intro n L htL _ G J _ _ _ _ S d k U hU hk g hg
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hb n
  obtain ⟨ψ,m,hg'⟩ := hU.signal (hk.trans h₂) (hu' n) hg h₃ h₄ (h₅ k hk)
  obtain ⟨H,hz,hp,ε,hε,f,_,γ,hγ,h₀,_,_,hs,hq,hf,he⟩ :=
    h (u n) (M n) L h₁ htL _ (U.card.trans hk) g ψ m hg'
  refine ⟨H,hz,hp,ε,hε,γ,hγ,⟨hU.step_smooth hs ?_,h₀⟩,?_,?_⟩
  · exact (Nat.mul_le_mul_right (B n) hk).trans (Nat.le_add_right _ _)
  · obtain ⟨q,hq,hq',hh⟩ := hq
    exact ⟨q,hq,hq'.trans (Nat.le_add_left _ _),hh⟩
  intro t _
  rw [he]
  rw [← mul_assoc (ε t)⁻¹,inv_mul_cancel_left,mul_inv_cancel_right]
  exact hf t

theorem CentralEstimate.detections (h : CentralEstimate e s) : Lifting.Bundle.Flag.Detections e s :=
  h.lie.detections

end SarnakK.PrimeTransfer.MarkWave
