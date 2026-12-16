module

public import SarnakK.SignBridgeVolumeRatio
public import SarnakK.LatticeMean

/-!
# Torus mixing from single and simultaneous short sections
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

open NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {C E : Type} [AddCommGroup C] [AddCommGroup E] [Fintype C] [Fintype E]
    {e : Coordinates K} {π : 𝓞 K →+ C} {σ : 𝓞 K →+ E} {D N q : ℕ}

theorem SectionAt.fibre_bound (hq : 0 < q) [Fintype (ModRing K q)]
    (hN : 0 < N) (hD : D ≤ N) (h : N+2*D ≤ q)
    (a : SectionAt e π D) (b : SectionAt e σ D) (p : SectionAt e (π.prod σ) D)
    (t : ModRing K q) :
    (fibreCount ((draw e hq π).pair (draw e hq σ) (·-·)) t : ℝ) * Fintype.card (ModRing K q) ≤
      (1 + slope dK * ((D:ℝ)/N)) *
        Fintype.card ((draw e hq π).pair (draw e hq σ) (·-·)).Index := by
  let m := q-2*D
  have h₁ := a.card_lower (show m+2*D ≤ q by omega)
  have h₂ := b.card_lower (show m+2*D ≤ q by omega)
  have hz := draw_pair_count e hq π σ p.lift p.size p.residue t
  rw [Fintype.card_prod] at hz
  have hi : Fintype.card ((draw e hq π).pair (draw e hq σ) (·-·)).Index =
      (net e q π).card * (net e q σ).card := by
    rw [← draw_card e hq,← draw_card e hq]; exact Fintype.card_prod _ _
  rw [card_modRing,hi,Nat.cast_pow,Nat.cast_mul]
  refine count_ratio dK (m := (m:ℝ)) (c := Fintype.card C) (b := Fintype.card E)
    (by positivity) (by positivity) (by exact_mod_cast hD) (by positivity)
    (by exact_mod_cast (show N ≤ m by omega))
    (by exact_mod_cast (show q = m+2*D by omega)) (by positivity) (by positivity)
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) ?_
  exact_mod_cast hz

variable {ι : Type} {R : ι → Type} [∀ i, AddCommGroup (R i)] [∀ i, Fintype (R i)]

theorem draw_mix (e : Coordinates K) (hq : 0 < q) [Fintype (ModRing K q)]
    (hN : 0 < N) (hD : D ≤ N) (h : N+2*D ≤ q)
    (r : ∀ i, 𝓞 K →+ R i) (hr : ∀ i, Nonempty (SectionAt e (r i) D))
    (hp : ∀ i j, i ≠ j → Nonempty (SectionAt e ((r i).prod (r j)) D)) :
    PairMix (fun i => draw e hq (r i)) (2 * (slope dK * ((D:ℝ)/N))) := by
  refine pairMix_of_count (by unfold slope; positivity) ?_
  intro i j hij t
  exact SectionAt.fibre_bound hq hN hD h (hr i).some (hr j).some (hp i j hij).some t

end SarnakK.DifferenceLaw
