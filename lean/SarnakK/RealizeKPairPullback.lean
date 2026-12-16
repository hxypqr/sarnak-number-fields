module

public import SarnakK.RealizeKPairComparison

/-!
# Returning a horizontal relation from either side of a comparison

The quotient row is a bounded integer multiple of a horizontal
form after scaling. Transfer through the graph on the right incurs
only the row cost of its common code. The witness denominator stays
unchanged.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev SimLift OrdinaryLaw Lifting MvPolynomial GraphLie
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D q r a b u d m t F : ℕ}
    {h : NilSize M s D} {L : SkewLaw r} {π : M.G → (Fin r → ℝ) × ℝ}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

theorem scaled_relation {I : Type} {f g : (I → ℝ) → ℝ} {S T : Set (I → ℝ)}
    {c : ℕ} {A B : ℝ} (h : Horizontal.Relation d f T m A)
    (he : ∀ x, g x = c * f x) (hs : S ⊆ T) (hd : d ≤ t) (hb : c*A ≤ B) :
    Horizontal.Relation t g S m B := by
  obtain ⟨P,hP,hP'⟩ := h
  refine ⟨C (c:ℤ)*P,(totalDegree_mul _ _).trans
    (by rw [totalDegree_C,zero_add]; exact hP.trans hd),?_⟩
  intro x hx
  have hx' := hP' x (hs hx)
  simp only [he,map_mul,eval₂Hom_C,Int.coe_castRingHom,Int.cast_natCast]
  rw [mul_left_comm,
    ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg _)).trans hb

def returnPower (n s a b u : ℕ) :=
  max (formPower n s (1+(u+a))) (pullPower n s (1+(u+a)) b + u)

theorem LinearQuotient.pullback (e : Coordinates K) (T : LinearQuotient h L q (D^a) π)
    (hd : CompareReady K p.dim s D) (hq : q ≤ D^b) (hr : r ≤ D)
    (ht : s ≤ t) (ht' : d ≤ t) (hF : D^returnPower p.dim s a b u ≤ F)
    {g : Fin p.dim → MvPolynomial J ℝ} {S U : Set V} (hS : S ⊆ U)
    {w : Fin r → ℤ} (hw : w ≠ 0) (hw' : ∀ i, |(w i:ℝ)| ≤ (D:ℝ)^u)
    (hrel : Horizontal.Relation d (fun y => ∑ i, (w i:ℝ) * (NilPair.vertex M π g y).1 i) U m ((D:ℝ)^u)) :
    ∃ W : HorizontalForm M t F, Horizontal.Relation t
      (fun y => W.value (M.law.coord.symm (coords g y))) S m F := by
  have hz (i) : (w i).natAbs ≤ D^u := by
    have hh := hw' i
    rw [← Int.cast_abs,← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have hrow := T.scalar_row hr hz
  obtain ⟨c,W,_,hc,he⟩ := hrow.form e T.qpos hq hd.basic.ready hd.sample
    (T.scalar_add w) (T.scalar_nonzero hw)
  have h₀ : 0 < D := le_trans (by decide) hd.basic.ready.two
  have h₁ : D^formPower p.dim s (1+(u+a)) ≤ F :=
    (Nat.pow_le_pow_right h₀ (le_max_left _ _)).trans hF
  let W' : HorizontalForm M t F := ⟨W.P,W.degree.trans ht,fun i => (W.height i).trans h₁,W.nz,W.add⟩
  refine ⟨W',scaled_relation (c := c) hrel (fun y => he _) hS ht' ?_⟩
  have h₂ : c * D^u ≤ F := by
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right h₀ (le_max_right _ _)).trans hF
  exact_mod_cast h₂

end SarnakK.PrimeTransfer.MarkWave.NilPair
