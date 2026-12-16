module

public import SarnakK.CornerCoordinates
public import SarnakK.CornerProfit
public import SarnakK.LatticeMean

/-!
# From a linear-cut wave on a residue slice to complex box uniformity
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open DifferenceLaw
open scoped ComplexConjugate
variable {N H s : ℕ} {B : Finset (𝓞 K)}

def cornerFactor (s : ℕ) := 8 * (2*s+3)

theorem cornerFactor_pos (s : ℕ) : 0 < cornerFactor s := by unfold cornerFactor; positivity

set_option maxHeartbeats 1800000 in
theorem corner_finite (e : Coordinates K) {m C k u : ℕ}
    (hc : 0 < C) (hu : 0 < u) (hk : k ≤ u) (hn : stepDivisor dK C u ≤ N)
    (hb : ∀ x ∈ B, ∀ j, |(e x j:ℝ)| ≤ N)
    (hm : (N:ℝ)^dK ≤ C * (B.card:ℝ))
    {f g : 𝓞 K → ℂ} (hf : ∀ x ∈ B, ‖f x‖ ≤ 1)
    (ht : CornerTable g (s+2) m (↑(32*u):ℝ)⁻¹) (q : Fin k → LinearCut K)
    (hr : (u:ℝ)⁻¹/8 * B.card <
      |(∑ x ∈ B, f x * conj (if ∀ i, cutAt (q i) x then g x else 0)).re|) :
    (↑(probeLoss (s+2) dK C (cornerFactor (s+2)) u m):ℝ)⁻¹ ^ (2^(s+2):ℕ) ≤
      complexBoxUniformity B (s+2) f ^ (2^(s+2):ℕ) := by
  let H := N / stepDivisor dK C u
  have hD := stepDivisor_pos dK hc hu
  have hN := hD.trans_le hn
  obtain ⟨hH,hHN,hprod,hprod'⟩ := step_sample hD hn
  obtain ⟨E,hE,he⟩ := cut_shift_error e hN hH hHN q
  obtain ⟨hd,hi,L,hL⟩ := corner_embedding e hN hHN hb (s+2)
  have hq : 0 < cornerModulus (s+2) N := by unfold cornerModulus; positivity
  let _ := modRing_finite K hq
  let _ := Fintype.ofFinite (ModRing K (cornerModulus (s+2) N))
  let w (x : 𝓞 K) : ℂ := if ∀ i, cutAt (q i) x then 1 else 0
  have hw : UnitTest w := by intro x; unfold w; split <;> simp
  refine hL.transfer (E := E) hd hf hw ht.conjugate (by positivity) ?_ (by positivity) ?_
  · intro x hx hxE a ha b hb'
    unfold w
    simp only [he x (hb x hx) hxE a ha b hb']
  · have hq' : cornerModulus (s+2) N = cornerFactor (s+2) * N := by
      unfold cornerModulus cornerFactor; ring
    have hh : (E.card:ℝ) ≤ (u:ℝ) * 10^dK * H * (N:ℝ)^(dK-1) :=
      hE.trans (by unfold H; gcongr)
    have hw' (x : 𝓞 K) : w x * conj (g x) =
        conj (if ∀ i, cutAt (q i) x then g x else 0) := by unfold w; split <;> simp
    simp only [gateMass,Finset.card_image_of_injOn hi,card_cube,card_modRing,hq',hw']
    exact corner_profit (s+2) m Module.finrank_pos hc (cornerFactor_pos _) hu hN
      (by positivity) hm hprod hprod' hh hr

end SarnakK.PrimeTransfer.MarkWave
