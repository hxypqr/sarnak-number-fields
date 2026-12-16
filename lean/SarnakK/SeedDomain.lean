module

public import SarnakK.SeedSites
public import SarnakK.SeedRadialBounds

/-!
# A fixed lower time window and an enlarged site cube
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw PrimeTransfer Metric MeasureTheory
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {T : ℕ → ℝ} {U : Ultrafilter ℕ}
    {W : EntropyWindow e T U} {m : ℕ} {R : ℝ}
local notation "dK" => Module.finrank ℚ K
local notation "X" => (Fin (Module.finrank ℚ K) → ℝ)

def querySites (e : Coordinates K) (m : ℕ) :=
  centredBox e (3*(radius m:ℝ)^2)

variable {a : 𝓞 K} {n : ℕ} {α γ C : ℝ} {P : Prepared a n α γ}
    {η : ProductIndex K → (𝓞 K)ˣ} {J : Finset K}

theorem Balanced.lower_window (h : Balanced e P C η) (hC : 0 < C)
    (hs : InitialShape W P.D.m R) :
    ∀ d ∈ P.D.family η, (timeMul e d) ⁻¹' W.region ⊆
      closedBall (0 : X) (2*C*R) := by
  intro d hd x hx
  rw [hs.region_eq] at hx
  have hx' : ‖timeMul e d x‖ ≤ (radius P.D.m:ℝ)*R := by
    simpa only [Set.mem_preimage,mem_closedBall,dist_zero_right] using hx
  rw [mem_closedBall,dist_zero_right]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (radius_pos P.D.m) : 0 < (radius P.D.m:ℝ))
  exact ((h d hd).2 x).trans ((mul_le_mul_of_nonneg_left hx' (by positivity)).trans_eq (by ring))

theorem Balanced.queries (h : Balanced e P C η) (hs : InitialShape W P.D.m R)
    (u : ↥J → 𝓞 K) {L : ℝ} (hL : 0 < L) (hlarge : 4*C*L ≤ radius P.D.m)
    (hu : ∀ b d : 𝓞 K, b*a = d →
      ∀ j : ↥J, ‖rawTime e (b*u j)‖ ≤ ‖timeMul e d‖ * L) :
    ∀ i, ∀ d ∈ P.D.family η, ∀ j : ↥J, ∃ k : ↥(querySites e P.D.m),
      k.val = W.site i + P.D.weak η d * u j := by
  intro i d hd j
  refine ⟨⟨_,?_⟩,rfl⟩
  apply (raw_centred e (by positivity) _).mpr
  have he := P.D.weak_eq η d hd
  rw [P.denom] at he
  have h₁ := (hu _ d he j).trans (mul_le_mul_of_nonneg_right (h d hd).1 hL.le)
  rw [map_add]
  apply (norm_add_le _ _).trans
  nlinarith only [hs.site_bound i,h₁,
    mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α:=ℝ) (radius P.D.m))]

theorem querySites_bound (e : Coordinates K) (m : ℕ) (k : ↥(querySites e m)) :
    ‖rawTime e k.val‖ ≤ 3*(radius m:ℝ)^2 :=
  (raw_centred e (by positivity) _).mp k.property

end SarnakK.Seed
