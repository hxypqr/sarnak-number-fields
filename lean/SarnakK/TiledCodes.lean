module

public import SarnakK.WordTiles
public import SarnakK.BallCodes
public import SarnakK.TimedStationarity

/-!
# From one sliding dictionary to any fixed enlargement

Each tile stores one original index. The number of tiles is fixed
before the prime scale grows, so the normalized logarithmic cost
still tends to zero. There is no independence assertion about the
different indices of the same point.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Filter Topology MeasureTheory PrimeTransfer OrdinaryLaw
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K}
    (D : BallCodes A) (e : Coordinates K) (M : ℝ)
local notation "Y" => TimedOrbit K
local notation "dK" => Module.finrank ℚ K

def tileWord (n : ℕ) (u : ↥(tiles e M) → D.J n) (x : 𝓞 K) : ℝ :=
  if h : address e (D.P n) x ∈ tiles e M then
    D.f n (u ⟨_,h⟩) (position e (D.P n) x)
  else 0

theorem tileWord_rate :
    letI := D.codes
    Tendsto (fun n => Real.log (Fintype.card (↥(tiles e M) → D.J n)) *
      Real.log (D.P n : ℝ) / (D.P n : ℝ)^dK) atTop (𝓝 0) := by
  let _ := D.codes
  have ht := D.rate.const_mul (Fintype.card ↥(tiles e M) : ℝ)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards with n
  rw [Fintype.card_fun,Nat.cast_pow,Real.log_pow]
  ring

set_option maxHeartbeats 1500000 in
def BallCodes.enlarge : BallCodes A where
  P := D.P
  large := D.large
  available := D.available
  J n := ↥(tiles e M) → D.J n
  codes n := by
    let _ := D.codes n
    infer_instance
  oneCode n := by
    obtain ⟨u⟩ := D.oneCode n
    exact ⟨fun _ => u⟩
  f := tileWord D e M
  bounded := by
    filter_upwards [D.bounded] with n hn u x
    unfold tileWord
    split
    · exact hn _ _
    · norm_num
  rate := by
    let _ := D.codes
    exact tileWord_rate D e M

def tilePick (pick : ∀ n, Y → D.J n) (n : ℕ) (y : Y) : (D.enlarge e M).J n :=
  fun i : ↥(tiles e M) => pick n (timedShift e (D.P n • i.val) y)

theorem tilePick_spec (hM : 0 ≤ M) (pick : ∀ n, Y → D.J n) (n : ℕ) (hn : 0 < D.P n)
    {μ : Measure Y} (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (F : Y → ℝ)
    (h : ∀ᵐ y ∂μ, ∀ i ∈ cube e (D.P n), D.f n (pick n y) i = F (timedShift e i y)) :
    ∀ᵐ y ∂μ, ∀ x ∈ centredBox e (M * D.P n),
      (D.enlarge e M).f n (tilePick D e M pick n y) x = F (timedShift e x y) := by
  have ht (a : ↥(tiles e M)) :=
    (hs (D.P n • a.val)).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr ht] with y hy x hx
  have ha := tile_address e hn hM hx
  have hp := hy ⟨_,ha⟩ (position e (D.P n) x) (tile_position e hn x)
  change tileWord D e M n (fun i => pick n (timedShift e (D.P n • i.val) y)) x = F (timedShift e x y)
  unfold tileWord
  rw [dite_eq_left ha]
  refine hp.trans (congrArg F ?_)
  refine Prod.ext rfl ?_
  change shiftState e _ (shiftState e _ y.2) = shiftState e x y.2
  rw [← shiftState_add,tile_reassemble]

end SarnakK.Hecke
