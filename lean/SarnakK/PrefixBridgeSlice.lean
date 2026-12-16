module

public import SarnakK.PrefixBridgeRows
public import SarnakK.LawEntropySlice

/-!
# Realizing both entropy slices on the sampled boxes

The lower slice reads a centered box, while the upper slice reads the
aligned cube. Each slice uses the same time law and site type as its
row links. The ratio loss is bounded using the original site count
and volume relative to the chosen subwindow.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory CellLaw Metric Hecke PrimeTransfer
open scoped Classical

theorem prefix_slice_ratio {a b c d M B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hB : 0 ≤ B) (hu : a ≤ M*b) (hv : c ≤ B*d) :
    b⁻¹ * (c/d) ≤ M*B*a⁻¹ := by
  rw [← div_eq_inv_mul,← div_eq_mul_inv,div_le_div_iff₀ hb ha,div_mul_eq_mul_div,div_le_iff₀ hd]
  exact (mul_le_mul hv hu ha.le (by positivity)).trans_eq (by ring)

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Y" => TimedOrbit K
local notation "Space" => (Fin (Module.finrank ℚ K) → ℝ)
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    (L : UpperBox e Ω R U A)

theorem UpperBox.prefix_mass_pos (hR : Tendsto R (U : Filter ℕ) atTop)
    {k : ℕ} (hk : 0 < k) : 0 < (L.law k : Measure Y).real Set.univ := by
  rw [L.mass hR hk]
  have hb := L.pos
  positivity

def UpperBox.prefixWindow (hR : Tendsto R (U : Filter ℕ) atTop)
    {k : ℕ} (hk : 0 < k) {s : Finset (𝓞 K)} (hs : s.Nonempty) : EntropyWindow e R U where
  V := ↥s
  finiteSites := inferInstance
  hasSite := hs.to_subtype
  site := Subtype.val
  injective := Subtype.val_injective
  region := closedBall 0 (L.B*k)
  bounded := isBounded_closedBall
  boundary := (convex_closedBall _ _).addHaar_frontier volume
  law := L.law k
  finiteLaw := inferInstance
  positive := L.prefix_mass_pos hR hk
  sampled := L.samples k

variable (Z : EntropyState e R U) {N k Q n : ℕ} {M B H : ℝ}

def UpperBox.prefixSlice (hR : Tendsto R (U : Filter ℕ) atTop)
    (hk : 0 < k) {s : Finset (𝓞 K)} (hs : s.Nonempty)
    (hi : closedBall (0 : Space) (L.B*k) ⊆ Z.region)
    (hv : ∀ x ∈ s, ∃ i, Z.site i = x)
    (hb : 0 ≤ B)
    (hu : Z.law.real Set.univ ≤ M*(L.law k : Measure Y).real Set.univ)
    (hc : (Fintype.card Z.V : ℝ) ≤ B*(s.card : ℝ)) : EntropySlice Z (M*B) where
  inner := L.prefixWindow hR hk hs
  inside := hi
  index x := (hv x.val x.property).choose
  site x := (hv x.val x.property).choose_spec.symm
  size := by
    have hd : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    have he := prefix_slice_ratio Z.positive (L.prefix_mass_pos hR hk)
      hd hb hu hc
    rw [← Fintype.card_coe] at he
    exact he

theorem prefix_centre_size (e : Coordinates K) {D Q : ℕ} (hD : 0 < D) :
    (Q : ℝ)^dK ≤ ((centredBox e ((D : ℝ)*Q)).card : ℝ) := by
  rw [centredBox_card,← Nat.cast_mul,Nat.floor_natCast,← Nat.cast_pow,Nat.cast_le]
  apply Nat.pow_le_pow_left
  exact (Nat.le_mul_of_pos_left Q hD).trans (by omega)

theorem prefix_centre_nonempty (e : Coordinates K) (H : ℝ) :
    (centredBox e H).Nonempty := by
  rw [← Finset.card_pos,centredBox_card]
  positivity

def UpperBox.prefixLowerSlice (hR : Tendsto R (U : Filter ℕ) atTop)
    (hk : 0 < k) (hq : H ≤ (Q : ℝ)^dK)
    (hi : closedBall (0 : Space) (L.B*((prefixPadding e*k : ℕ) : ℝ)) ⊆ Z.region)
    (hv : ∀ x : 𝓞 K, ‖rawTime e x‖ ≤ (prefixPadding e : ℝ)*Q → ∃ i, Z.site i = x)
    (hb : 0 ≤ B)
    (hu : Z.law.real Set.univ ≤ M*(L.law (prefixPadding e*k) : Measure Y).real Set.univ)
    (hc : (Fintype.card Z.V : ℝ) ≤ B*H) : EntropySlice Z (M*B) :=
  L.prefixSlice Z hR (Nat.mul_pos (prefixPadding_pos e) hk)
    (prefix_centre_nonempty e ((prefixPadding e : ℝ)*Q)) hi
    (fun x hx => hv x ((raw_centred e (by positivity) x).mp hx)) hb hu
    (hc.trans (mul_le_mul_of_nonneg_left
      (hq.trans (prefix_centre_size e (prefixPadding_pos e))) hb))

def UpperBox.prefixUpperSlice (hR : Tendsto R (U : Filter ℕ) atTop)
    (hN : 0 < N) (hk : 0 < k) (hn : 0 < n) (hs : (N : ℝ)^dK * H ≤ (n : ℝ)^dK)
    (hi : closedBall (0 : Space) (L.B*((3*N*k : ℕ) : ℝ)) ⊆ Z.region)
    (hv : ∀ x : 𝓞 K, ‖rawTime e x‖ ≤ n → ∃ i, Z.site i = x)
    (hb : 0 ≤ B)
    (hu : Z.law.real Set.univ ≤ M*(L.law (3*N*k) : Measure Y).real Set.univ)
    (hc : (Fintype.card Z.V : ℝ) ≤ B*((N : ℝ)^dK * H)) : EntropySlice Z (M*B) :=
  L.prefixSlice Z hR (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) hN) hk)
    (s := cube e n) (by rw [← Finset.card_pos,card_cube]; positivity) hi
    (fun x hx => hv x (cube_raw e hx)) hb hu
    (hc.trans (mul_le_mul_of_nonneg_left (by rw [card_cube,Nat.cast_pow]; exact hs) hb))

end SarnakK.OrdinaryLaw
