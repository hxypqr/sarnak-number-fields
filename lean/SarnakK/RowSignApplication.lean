module

public import SarnakK.RowSignForms
public import SarnakK.RowSignSaving

/-!
# Applying the linear-forms estimate to the two centred systems
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "dK" => Module.finrank ℚ K

private theorem cube_weighted_sum (B : Finset (𝓞 K)) (w : ℕ)
    (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m) :
    (∑ x ∈ latticeDomain K B w b, ∏ v ∈ S, principalMangoldt
      (vertex (𝓞 K) v b + ((classModulus w : 𝓞 K) • vertex (𝓞 K) v) x)) =
    latticeSum K B w S b := by
  simp only [latticeSum,map_add,map_smul,LinearMap.smul_apply]

private theorem pair_weighted_sum (B : Finset (𝓞 K)) (w : ℕ)
    (v : Finset (Fin m)) (b : CubeSpace (𝓞 K) m) :
    (∑ x ∈ latticeDomain K B w b ×ˢ latticeDomain K B w b, ∏ j : Bool, principalMangoldt
      (vertex (𝓞 K) v b +
        ((classModulus w : 𝓞 K) • pairForm (K := K) (vertex (𝓞 K) v) j) x)) =
    pairSum K B w v b := by
  simp only [pairSum,map_add,map_smul,Fintype.prod_bool,LinearMap.smul_apply]
  rfl

set_option maxHeartbeats 1500000 in
/-- Both applications are made with the same error constant.
In particular the cutoff and the representatives are chosen only
after the uniform threshold for the number and dimension of forms. -/
theorem KaiLinear.quantitative {e : Coordinates K} (h : KaiLinear e) :
    QuantitativeKai e := by
  intro m hm
  obtain ⟨C,hC,h'⟩ := h 4 (by decide) (dK*(m+1)*2) (2^m)
  obtain ⟨r,hr⟩ := eventually_atTop.mp h'
  filter_upwards [kai_saving hC m r] with i hi
  intro R hR w _ hw b hb
  obtain ⟨hscale,hpos,hht,hpair,hmany⟩ := hi R hR
  have hF := hr (classScale R) hscale
  have hN : 0 < classScale R := Nat.mul_pos (by decide : 0 < 3) hpos
  have hb' : ‖realParameters e b‖ ≤ (classScale R:ℝ) :=
    hb.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))
  have hq := classModulus_pos w
  have hH : (classModulus w:ℝ)*((m:ℝ)+1) ≤ Real.log (classScale R)^4 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (by positivity)).trans hht
  obtain ⟨hconv,hmeas,hbox,hint⟩ := cubeGeometry e w b hpos hb
  have hd : Fintype.card (Axis dK m) = dK*(m+1) := by simp [Axis]
  constructor
  · intro S hs hdim hker
    have hS : S.card ≤ 2^m := by simpa using Finset.card_le_univ S
    have hL := hF _ _ _ (cubeCoordinates e m) (by rwa [hd]) (by rw [hd]; omega)
      S hs hS (fun v => vertex (𝓞 K) v b) (fun v => (classModulus w : 𝓞 K) • vertex (𝓞 K) v)
      (fun v _ => cube_height e v b hN hb' hq hH)
      (fun j hj k hk hjk => (hker j hj k hk hjk).2.1) _ (cube_densities w S b)
      _ hconv hmeas hbox _ hint
    rw [hd,cube_weighted_sum] at hL
    exact hL.trans hmany
  intro v hdim hker
  have hd' : Fintype.card (Axis dK m ⊕ Axis dK m) = dK*(m+1)*2 := by
    rw [Fintype.card_sum,hd,mul_two]
  obtain ⟨hmeas',hvol⟩ := pairBody_volume hmeas
  have hS : (Finset.univ : Finset Bool).card = 2 := by simp
  have hm' : 2 ≤ (2:ℕ)^m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ m by omega)
  have hL := hF _ _ _ (pairCoordinates (cubeCoordinates e m)) (by rwa [hd']) hd'.le
    Finset.univ hS.ge (hS.le.trans hm') (fun _ : Bool => vertex (𝓞 K) v b)
    (fun j => (classModulus w : 𝓞 K) • pairForm (K := K) (vertex (𝓞 K) v) j)
    (fun j _ => pair_height e v b hN hb' hq hH j)
    (fun j _ k _ hjk => pair_kernel w v hker j k hjk) _ (pair_densities w v b)
    _ (pairBody_convex hconv) hmeas' (pairBody_box hbox) _
    (pairBody_integral (cubeCoordinates e m) hint)
  rw [hd',pair_weighted_sum,hvol,hS] at hL
  exact hL.trans hpair

end SarnakK.PrimeClasses
