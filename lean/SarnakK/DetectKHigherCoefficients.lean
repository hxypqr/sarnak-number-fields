module

public import SarnakK.DetectKCost

/-! # The inverse theorem for all directional coefficients above the first -/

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


variable {d j : ℕ} {x : 𝓞 K}

set_option maxHeartbeats 700000 in
theorem Direction.next (hj : 0 < j) (hj' : j ≤ d) (ih : Direction e d j x)
    (high : ∀ i, j+1 < i → i ≤ d+1 → Direction e (d+1) i x) :
    Direction e (d+1) (j+1) x := by
  obtain ⟨I,hI⟩ := ih
  obtain ⟨J,hJ⟩ := uniform (Finset.Ioc (j+1) (d+1)) (fun i => i) (fun _ => x)
    (e := e) (d := d+1) (fun i hi => (Finset.mem_Ioc.mp hi).elim (high i))
  let C := ∑ i, (e x i).natAbs*2
  let D (M : ℕ) := 512*(C+1)*M^4
  let B (M : ℕ) := (16*M^2)^I + M^J
  have hD : Cost D := (Cost.const (512*(C+1))).mul (Cost.param.pow 4)
  have hB : Cost B := (((Cost.const 16).mul (Cost.param.pow 2)).pow I).add (Cost.param.pow J)
  obtain ⟨E,hE⟩ := (hD.add hB).add (Cost.step d j hD hB)
  refine ⟨E,?_⟩
  intro M L hM hL f hf hm
  have hp : 0 < M := by omega
  specialize hE M hM
  change D M + B M + stepCost d j (D M) (B M) ≤ M^E at hE
  have hd : 16*(C+1)*M^2 ≤ D M := by
    unfold D
    gcongr <;> omega
  obtain ⟨A,hs,hA,hit⟩ := many hp (hd.trans (by omega)) (translation e x) hm
  have h₁ : (16*M^2)^I ≤ B M := Nat.le_add_right _ _
  have h₂ : M^J ≤ B M := Nat.le_add_left _ _
  refine Bound.mono (descend (D := D M) (B := B M)
    (by unfold D; positivity) (by unfold B; positivity) hj hj' (by omega) hf x hs hA ?_ ?_) (by omega)
  · intro i hi hi'
    exact (hJ M L hM (by omega) f hf hm i (Finset.mem_Ioc.mpr ⟨hi,hi'⟩)).mono h₂
  intro h hh
  exact (hI (16*M^2) L (by
    have : 0 < M^2 := by positivity
    omega)
    (by omega) _ (delta_span hf _) (hit h hh)).mono h₁

def All (e : Coordinates K) (d : ℕ) :=
  ∀ i, 0 < i → i ≤ d → ∀ x, Direction e d i x

theorem All.higher (ih : All e d) (hj : 2 ≤ j) (hj' : j ≤ d+1) (x : 𝓞 K) :
    Direction e (d+1) j x := by
  suffices aux : ∀ n k : ℕ, 2 ≤ k → k ≤ d+1 → d+1-k = n → Direction e (d+1) k x from
    aux _ j hj hj' rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ind =>
    rintro (_|k) hk hk' he
    · omega
    apply Direction.next (by omega) (by omega) (ih _ (by omega) (by omega) x)
    intro i hi hi'
    exact ind _ (show d+1-i < n by omega) i (by omega) hi' rfl

end SarnakK.PrimeTransfer.MarkWave.Weyl
