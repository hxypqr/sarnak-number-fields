module

public import SarnakK.HeckeBridgeCells
public import SarnakK.LevelRecovery

/-!
# Finite levels on one concentrated prime cell

The family at the first scale is a full prime ball. Only after
transferring the correlation do we pass to a narrow piece. The level
construction is requested solely on pieces with positive marked bias
and a reciprocal-mass lower bound. In the second interval the exponent
can be multiplied by any fixed positive integer.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open Filter NumberField PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "Test" => (𝓞 K → ℂ)
local notation "dK" => Module.finrank ℚ K

theorem spaced_indices {H : ℕ → ℕ} {X : ℕ → ℝ} (hh : Tendsto H atTop atTop)
    (hs : Subpower H X) {D k g : ℕ} (hD : 1 < D) (hk : 1 ≤ k) (hg : 1 ≤ g) :
    ∃ a b : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
      (∀ j, b j = g * (D * a j)) ∧ (∀ᶠ j in atTop, D * a j ≤ b j) ∧
      Subpower (fun j => 2 ^ b j) X ∧ ∀ᶠ j in atTop,
        2 ^ (k * D * (D * a j)) ≤ H j ∧ H j < 2 ^ (k * D * (D * (a j + 1))) := by
  obtain ⟨a,b,ha,hb,he,hslow,hlo,hhi⟩ := dyadic_indices hh hs hD hk
  have hle (j : ℕ) : b j ≤ g * b j := Nat.le_mul_of_pos_left _ hg
  refine ⟨a,fun j => g * b j,ha,tendsto_atTop_mono hle hb,
    fun j => congrArg (g * ·) (he j),Eventually.of_forall (fun j => (he j).symm.le.trans (hle j)),
    ?_,?_⟩
  · intro r
    filter_upwards [hslow (g * r)] with j hj
    rw [mul_comm g (b j),pow_mul,Nat.cast_pow,← pow_mul]
    exact hj
  · filter_upwards [hlo] with j hj
    rw [he j] at hj
    exact ⟨hj,hhi j⟩

/-- The order of the choices allows the cell width to depend on the level
parameters. The mass constant can be arbitrarily small, but fixed before
the limit. The two scalar inequalities localize the scale index a. -/
def BallSupply.CellLevels (e : Coordinates K) (tests : ℕ → Set Test) : Prop :=
  ∀ m : ℕ, ∀ L : ℝ, 1 < L → ∀ (H : ℕ → ℕ) (X : ℕ → ℝ),
    Tendsto H atTop atTop → Tendsto X atTop atTop → Subpower H X →
    ∀ D : ℕ, 1 < D → ∀ M R u : ℝ, 0 < M → 0 < R → 0 < u →
    ∃ J : ℕ, 2 ≤ J ∧ ∃ d : Parameters J (2 * (M+1)) R u,
    ∃ k g : ℕ, 1 ≤ k ∧ 1 ≤ g ∧ ∃ ξ : ℝ, 0 < ξ ∧ ∀ c : ℝ, 0 < c →
    ∀ᶠ j in atTop, ∀ a : ℕ, 2 ^ (k * D * (D * a)) ≤ H j →
      H j < 2 ^ (k * D * (D * (a + 1))) →
      let b := g * (D * a)
      ∀ i ∈ Finset.Ico a (D * a), ∀ F : Test,
        (∀ n, ‖F n‖ ≤ 1) → (∀ n ∉ annulus K (2 * L) (X j), F n = 0) →
        testEnergy F ≤ R ^ 2 → LocalPieces e (tests m) (H j) F →
        ∀ P, A.Cell i ξ c P → u < totalPair P (dyadicRange A.T D b) 1 F →
        Nonempty (LevelFamily P (annulus K (4 * L) (X j / ((2^i : ℕ) : ℝ)))
          (Finset.Ico b (D * b)) (fun r => A.T (2^r)) d F)

set_option maxHeartbeats 2200000 in
theorem BallSupply.sparse_of_cells (e : Coordinates K)
    {tests : ℕ → Set Test} (hu : A.CellLevels e tests) : SparseSeparatedTests e tests := by
  intro m L hL H X hh hx hs ρ hr
  obtain ⟨C,hC,h⟩ := dyadic_mark_transfer e A.T A.lower A.inj A.bounds hL hh hx hs hr
  refine ⟨C,hC,fun δ hδ => ?_⟩
  have hl := zero_lt_one.trans hL
  let u := (ρ * δ / (4 * L ^ dK)) / 2
  have hpos : 0 < u := by unfold u; positivity
  obtain ⟨R,hR,hinput⟩ := annulus_harmonic_bound e (L := 2 * L) (by linarith)
  obtain ⟨M,hM,hbottom⟩ := annulus_harmonic_bound e (L := 4 * L) (by linarith)
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hbottom
  obtain ⟨D,hD,htr⟩ := h δ hδ 1 zero_lt_one
  obtain ⟨J,hJ,d,k,g,hk,hg,ξ,hξ,hfam⟩ := hu m L hL H X hh hx hs D hD M R u hM hR hpos
  obtain ⟨a,b,ha,hb,he,hab,hslow,hidx⟩ := spaced_indices hh hs hD hk hg
  obtain ⟨c,hc,hsel⟩ := A.select_cell hξ hM hpos
  obtain ⟨N,hN⟩ := eventually_atTop.1 hsel
  obtain ⟨_,_,hpieces⟩ := A.dyadic_lower
  obtain ⟨N',hN'⟩ := eventually_atTop.1 hpieces
  have ht := (subpower_div_dyadic
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp hb) hslow).1
  filter_upwards [htr a b ha hb hab hslow,hfam c hc,hab,hidx,hx.eventually hinput,
    hx.eventually (eventually_gt_atTop 0),ht.eventually (eventually_ge_atTop Y),
    ha.eventually (eventually_ge_atTop N),hb.eventually (eventually_ge_atTop N'),
    hb.eventually (eventually_gt_atTop 0)] with j htr' hfamily hj hscale hmass hX hy hn hn' hb'
  intro E hE hsep w hw
  by_contra! hden
  obtain ⟨i,hI,F,hF,hout,hlocal,_,_,hvar,hpair⟩ :=
    htr' E hE hsep hden.le (tests m) w hw
  have hloc : LocalPieces e (tests m) (H j) F := by
    intro r hrr z
    rcases hlocal r hrr z with hz|⟨y,z',hz',hy⟩
    · exact Or.inl hz
    · exact Or.inr ⟨y.val,z',w y,hz',hy⟩
  have henergy := (energy_on_window F _ hout hF).trans hmass
  have hib := (Finset.mem_Ico.mp hI).2.trans_le hj
  let Z := X j / ((2^i : ℕ) : ℝ)
  have hZ : X j / ((2 ^ b j : ℕ) : ℝ) ≤ Z :=
    div_le_div_of_nonneg_left hX.le (by positivity)
      (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hib.le))
  have hv := hvar Z hZ
  rw [one_pow] at hv
  have hone := hY Z (hy.trans hZ)
  let I := Finset.Ico (b j) (D * b j)
  have hne : I.Nonempty := Finset.nonempty_Ico.mpr
    (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hD hb')
  have hdis : ∀ p ∈ A.T (2^i), ∀ q ∈ dyadicRange A.T D (b j),
      Ideal.span {q} ≠ Ideal.span {p} := by
    intro p hpi q hq heq
    unfold dyadicRange at hq
    obtain ⟨r,hk',hqr⟩ := Finset.mem_biUnion.mp hq
    have hri := (dyadic_ideal_unique A.T A.inj A.bounds i r p hpi q hqr heq.symm).1
    exact hib.not_ge ((Finset.mem_Ico.mp hk').1.trans_eq hri.symm)
  have hp (p : 𝓞 K) (h : p ∈ A.T (2^i)) := (A.bounds _ p h).1
  have hq : ∀ q ∈ dyadicRange A.T D (b j), Prime (Ideal.span {q}) :=
    dyadic_prime A.T A.bounds I
  have hbig : 2 * u ≤ totalPair (A.T (2^i)) (dyadicRange A.T D (b j)) 1 F := by
    rw [totalPair_eq _ _ _ _ _ hout,
      trlevels _ hp _ (orderedMass_one_mul _ _ hp hq hdis) _ F hout 0]
    exact (show 2 * u = ρ * δ / (4 * L ^ dK) by unfold u; ring).le.trans hpair
  obtain ⟨P,hP,hgain⟩ := hN i (hn.trans (Finset.mem_Ico.mp hI).1) L (X j) hl _
    hq hdis hone hv F hF hout hbig
  have hfamily' := hfamily (a j) hscale.1 hscale.2 i hI F hF hout henergy hloc P hP
  rw [← he j] at hfamily'
  obtain ⟨L'⟩ := hfamily' hgain
  have hf : (Function.support F).Finite := by
    apply (annulus K (2 * L) (X j)).finite_toSet.subset
    intro x hx'
    by_contra h'
    exact hx' (hout x h')
  exact hgain.not_ge (marked_amplification (Q := fun r => A.T (2^r)) (d := d) hne
    (fun r hri => (hN' r (hn'.trans (Finset.mem_Ico.mp hri).1)).1)
    (dyadic_pairwise A.T A.inj A.bounds I) hq hM.le hR (by omega : 1 ≤ J) hone hv hf henergy
    (fun p h => hp p (hP.1 h)) (fun p h => hdis p (hP.1 h)) L').le

/-- Only one supply is needed in the finite level argument. The chosen
supply and the construction of its levels may use the Hecke hypothesis. -/
theorem both_of_cells_and_rows {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : MitsuiBalls K)
    (hu : Hypothesis K → ∃ B : BallSupply K, ∀ e : Coordinates K,
      B.CellLevels e (pulledTests e W))
    (hp : Hypothesis K → PredictedRows K W) : Theorem12 K ∧ Theorem11 K := by
  have hmain (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    obtain ⟨B,hB⟩ := hu hK
    refine both_of_sparse_and_mixtures hi ?_ (mixtures_of_predicted_rows hs.origin (hp hK))
    exact fun _ e => sparse_of_separated (B.sparse_of_cells e (hB e))
  exact ⟨fun hK => (hmain hK).1 hK,fun hK => (hmain hK).2 hK⟩

end SarnakK.Hecke
