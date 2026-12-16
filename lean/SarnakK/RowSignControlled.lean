module

public import SarnakK.RowSignIntegral
public import SarnakK.RowSignPatterns

/-!
# Controlled model replacement implies all short prime patterns
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

open Hecke NumberField
variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

/-- A common cutoff and model bound for all scales above a threshold,
with only the requested accuracy varying along the sequence. -/
def ControlledModel (e : Coordinates K) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ C : ℝ, 1 ≤ C →
    ∀ δ : ℕ → ℝ, RealTowerBound (fun n => (δ n)⁻¹) → (∀ n, 0 < δ n) →
    ∃ w T : ℕ → ℕ, ∃ A : ℕ → ℝ, TowerBound w ∧ TowerBound T ∧ RealTowerBound A ∧
      (∀ n, 0 < A n) ∧ (∀ n x, |primeModel K (w n) x| ≤ A n) ∧
      ∀ n i : ℕ, T n ≤ i →
        boxUniformity (centredBox e (C*((2^i:ℕ):ℝ))) m
          (fun x => principalMangoldt x - primeModel K (w n) x) ≤ δ n

theorem slopeVolume_tower (a d : ℕ) {R : ℕ → ℕ} (hR : TowerBound R) :
    TowerBound (fun n => slopeVolume d a (R n)) :=
  (((TowerBound.const 8).mul ((hR.pow d).add ((TowerBound.const (a+1)).mul hR))).pow d).pow 2

set_option maxHeartbeats 800000 in
theorem ControlledModel.patterns {e : Coordinates K} (h : ControlledModel e) :
    ShortPatterns e := by
  intro s hs C hC R hR hr ε hε he
  let a := ⌈C⌉₊
  let L (n : ℕ) := (slopeVolume dK a (R n):ℝ)
  have hp (n : ℕ) : 0 < L n := by
    have := hr n
    unfold L slopeVolume
    positivity
  have hL : RealTowerBound L :=
    ⟨_,slopeVolume_tower a dK hR,fun _ => le_rfl⟩
  let δ (n : ℕ) := ε n / (2 * L n)
  have hd (n : ℕ) : 0 < δ n := div_pos (he n) (by have := hp n; positivity)
  have hδ : RealTowerBound (fun n => (δ n)⁻¹) := by
    have h' := (RealTowerBound.const 2).mul hL (fun n => (hp n).le)
    refine (h'.mul hε (fun n => (inv_pos.mpr (he n)).le)).mono fun n => ?_
    unfold δ
    rw [inv_div,div_eq_mul_inv]
  have hs' : 2 ≤ (2:ℕ)^s := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
  obtain ⟨w,T,A,_,hT,hA,hA',hM,hU⟩ := h (2^s) hs' C hC δ hδ hd
  let k := 2^(2^s : ℕ)
  let H (n : ℕ) := ((δ n)⁻¹^(k-1) * A n ^ k) * L n
  have hH : RealTowerBound H :=
    ((hδ.pow (fun n => (inv_pos.mpr (hd n)).le) (k-1)).mul
      (hA.pow (fun n => (hA' n).le) k) (fun n => pow_nonneg (hA' n).le _)).mul
        hL (fun n => (hp n).le)
  refine ⟨T,H,hT,hH,fun n => ?_,?_⟩
  · have := hA' n
    have := hp n
    have := hd n
    unfold H
    positivity
  intro n i hi c hci hc0 hc f hf _
  let W (v : Finset (Fin s)) (x : 𝓞 K) := vertexConj v.card (f x)
  have hW (v) (_ : v ∈ Finset.univ) (x) : ‖W v x‖ ≤ 1 := by
    unfold W vertexConj
    split
    · exact hf x
    rw [Complex.norm_conj]
    exact hf x
  have h₀ : W ∅ = f := by funext x; simp [W,vertexConj]
  let B := centredBox e (C*((2^i:ℕ):ℝ))
  have hB (y) (hy : y ∈ B) (l) : (e y l).natAbs ≤ a*2^i := by
    refine ((mem_centredBox e _ _).mp hy l).trans (Nat.floor_le_of_le ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
  have hc' : (Finset.univ : Finset (Finset (Fin s))).card = 2^s := by simp
  have h' := integer_replace e Finset.univ (by rw [hc']; exact hs') ∅ (Finset.mem_univ _) c
    hc0 hci (hr n) (by positivity : 0 < (2:ℕ)^i) hc B hB
    principalMangoldt (primeModel K (w n)) (hA' n) (fun x _ => hM n x)
    (hd n) (by rw [hc']; exact hU n i hi) W hW
  rw [hc',h₀] at h'
  have hcost : 2 * δ n * L n = ε n := by
    unfold δ
    have := hp n
    field_simp
  exact h'.trans_eq (by
    change (_ + _ * _) * L n * _ * _ = _
    rw [add_mul,hcost,mul_right_comm _ _ (L n)])

end SarnakK.PrimeTransfer.MarkWave
