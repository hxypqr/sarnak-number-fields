module

public import SarnakK.HeckeBridgeCubeScale
public import SarnakK.MarkWaveBase

/-!
# A common subcube length in both prime ranges
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

open Hecke OrdinaryLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
variable {e : Coordinates K} {p : 𝓞 K} {q L H N : ℕ}

open Vertical LiftScale
variable {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {u C h i D B : ℕ}

theorem Packed.nonempty {d : ↥P} {r : PrimeAlphabet P d} (b : Packed e P N d r) :
    Nonempty (Slice (cubeClasses e P N) d r) := by
  have h₁ : (0:ℝ) < N := Nat.cast_pos.mpr b.pos
  have h₂ := (pow_pos h₁ dK).trans_le b.lower
  have h₃ := pos_of_mul_pos_right h₂ (by positivity)
  exact Fintype.card_pos_iff.mp (Nat.cast_pos.mp
    (pos_of_mul_pos_right h₃ (Nat.cast_nonneg _)))

/-- The lower bound B can be chosen after fixing the complexity. -/
structure WindowScale (e : Coordinates K) (P : Finset (𝓞 K))
    [∀ d, Fintype (PrimeAlphabet P d)] (i h u D B L : ℕ) : Prop where
  pos : 0 < L
  large : B ≤ L
  ratio : h ≤ D*L
  packed : ∀ d r, Packed e P (2^i*h) d r
  small : ∀ d : ↥P, ∀ q : ℕ, 0 < q → q ≤ u →
    ‖timeMul e d.val‖ * ((rays dK u * spacing dK q L:ℕ):ℝ) ≤ ((2^i*h:ℕ):ℝ)

theorem window_scale (e : Coordinates K) {u b : ℕ → ℕ}
    (hu : TowerBound u) (hp : ∀ m, 0 < u m) (hb : TowerBound b) :
    ∃ D T : ℕ → ℕ, TowerBound D ∧ TowerBound T ∧ ∀ m i, T m ≤ i →
      ∀ {A : BallSupply K} {ξ c : ℝ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)]
        {h : ℕ}, A.Cell i ξ c P → SideRange i h →
        ∃ L, WindowScale e P i h (u m) (D m) (b m) L := by
  obtain ⟨C,hC,h⟩ := multiplier_bound e
  obtain ⟨j,hj⟩ := eventually_atTop.mp (lower_rows e)
  let c := ⌈C⌉₊
  have hc : 0 < c := Nat.ceil_pos.mpr hC
  let M (m : ℕ) := divisor dK c (u m)
  have hM : TowerBound M := divisor_tower dK c hu
  refine ⟨fun m => 2*M m,_,(TowerBound.const 2).mul hM,
    (TowerBound.const j).maximum (hM.mul (hb.add (TowerBound.const 1))),?_⟩
  intro m i hi A ξ a P _ h₀ H hh
  obtain ⟨hi',hm⟩ := max_le_iff.mp hi
  have hr : (i+1)^7 ≤ h₀ := hh.2.elim And.left
    (fun h₁ => (Nat.le_mul_of_pos_left _ (by positivity)).trans h₁)
  have h₁ : M m * (b m + 1) ≤ h₀ := hm.trans
    ((Nat.le_succ _).trans ((Nat.le_self_pow (by decide) _).trans hr))
  have h₂ : 0 < M m := divisor_pos _ hc (hp m)
  let l := h₀ / M m
  have hl : b m + 1 ≤ l := (Nat.le_div_iff_mul_le h₂).mpr
    ((mul_comm _ _).le.trans h₁)
  have hl' : 0 < l := Nat.succ_le_iff.mp ((Nat.le_add_left _ _).trans hl)
  refine ⟨l,hl',by omega,?_,?_,?_⟩
  · calc
      h₀ ≤ M m * (l + 1) := (Nat.lt_mul_div_succ _ h₂).le
      _ ≤ M m * (2*l) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · intro d r
    have hv := hj i hi' H (Nat.mul_le_mul_left _ hr) d r
    rw [Fintype.card_coe,card_cube,Nat.cast_pow] at hv
    exact ⟨(prime_sign (H.prime _ d.property)).1,Nat.mul_pos (by positivity) hh.pos,
      fun _ _ he => Subtype.ext (Subtype.ext he), fun v => v.val.property,fun v => v.property,hv⟩
  intro d q _ hq
  have hd : ‖timeMul e d.val‖ ≤ (c:ℝ)*((2^i:ℕ):ℝ) :=
    (h A _ _ (H.1 d.property)).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  exact slide_cost hd hl' hq (Nat.mul_div_le _ _)

end SarnakK.PrimeTransfer.MarkWave
