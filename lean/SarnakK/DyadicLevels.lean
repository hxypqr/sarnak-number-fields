module

public import SarnakK.MarkedAmplification
public import SarnakK.DyadicGain

/-!
# Finite amplification on separated local tests

Use the two intervals supplied by the dyadic mark transfer. The first
box may be subdivided after the local test has been chosen. At the
other endpoint, the analytic estimate concerns just one second box.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter Amplification
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
local notation "dK" => Module.finrank ℚ K

/-- No estimate at level one, at the bottom or in the interior occurs here.
The first box is the disjoint union of nonempty pieces. -/
def PieceFamilies (P S : Finset (𝓞 K)) (I : Finset ℕ) (Q : ℕ → Finset (𝓞 K))
    {J : ℕ} {B R u : ℝ} (d : Parameters J B R u) (F : Test) : Prop :=
  ∃ U : Finset ℕ, ∃ V : ℕ → Finset (𝓞 K), U.Nonempty ∧
    (∀ i ∈ U, (V i).Nonempty) ∧ Set.PairwiseDisjoint (↑U) V ∧ U.biUnion V = P ∧
    ∀ i ∈ U, Nonempty (LevelFamily (V i) S I Q d F)

/-- A sufficient analytic input for a direct dyadic argument. The interval
choice must work for every local test at the indicated side. The statement
does not assert the existence of a raising construction. -/
def DyadicLevels (T : ℕ → Finset (𝓞 K)) (e : Coordinates K) (tests : ℕ → Set Test) : Prop :=
  ∀ m : ℕ, ∀ L : ℝ, 1 < L → ∀ (H : ℕ → ℕ) (X : ℕ → ℝ),
    Tendsto H atTop atTop → Tendsto X atTop atTop → Subpower H X →
    ∀ D : ℕ, 1 < D → ∀ M R u : ℝ, 0 < M → 0 < R → 0 < u →
    ∃ J : ℕ, 2 ≤ J ∧ ∀ d : Parameters J (2 * (M+1)) R u,
    ∃ a b : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
      (∀ᶠ j in atTop, D * a j ≤ b j) ∧ Subpower (fun j => 2 ^ b j) X ∧
      ∀ᶠ j in atTop, ∀ i ∈ Finset.Ico (a j) (D * a j), ∀ F : Test,
        (∀ n, ‖F n‖ ≤ 1) → (∀ n ∉ annulus K (2 * L) (X j), F n = 0) →
        testEnergy F ≤ R ^ 2 → LocalPieces e (tests m) (H j) F →
        PieceFamilies (T (2^i)) (annulus K (4 * L) (X j / ((2^i : ℕ) : ℝ)))
          (Finset.Ico (b j) (D * b j)) (fun k => T (2^k)) d F

theorem pieces_lowered_lt {P S A : Finset (𝓞 K)} {I : Finset ℕ}
    {Q : ℕ → Finset (𝓞 K)} {M R u : ℝ} {J : ℕ} {F : Test}
    {d : Parameters J (2 * (M + 1)) R u}
    (hi : I.Nonempty) (hne : ∀ i ∈ I, (Q i).Nonempty)
    (hdis : Set.PairwiseDisjoint (↑I) Q)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hq : ∀ q ∈ I.biUnion Q, Prime (Ideal.span {q}))
    (hd : ∀ p ∈ P, ∀ q ∈ I.biUnion Q, Ideal.span {q} ≠ Ideal.span {p})
    (hm : 0 ≤ M) (hr : 0 < R) (hj : 1 ≤ J)
    (hone : harmonicMoment S (fun _ => 1) ≤ M ^ 2)
    (herr : harmonicMoment S (fun n => orderedMass (I.biUnion Q) 1 n - 1) ≤ 1)
    (hf : ∀ n ∉ A, F n = 0) (he : testEnergy F ≤ R ^ 2)
    (hpieces : PieceFamilies P S I Q d F) :
    (harmonic (preimages P A) (level P (orderedMass (I.biUnion Q) 1) 0) (lower P F)).re < u := by
  have hs : (Function.support F).Finite := by
    apply A.finite_toSet.subset
    intro n hn
    by_contra h
    exact hn (hf n h)
  obtain ⟨U,V,hU,hV,hdV,hUV,hL⟩ := hpieces
  subst P
  have h := marked_partition hi hne hdis hq hm hr hj hone herr hs he hU hV hdV hp hd hL
  rw [totalPair_eq _ _ _ _ A hf, trlevels _ hp _ (orderedMass_one_mul _ _ hp hq hd) A F hf 0] at h
  exact h

set_option maxHeartbeats 1800000 in
theorem sparse_of_levels (T : ℕ → Finset (𝓞 K)) (e : Coordinates K)
    (hT : MitsuiLower T id atTop)
    (hi : ∀ n, Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑(T n))
    (hp : ∀ n, ∀ p ∈ T n, Prime (Ideal.span {p}) ∧
      (Ideal.absNorm (Ideal.span {p}) : ℝ) ∈ Set.Icc (3/4 * (n : ℝ)^dK) (5/4 * (n : ℝ)^dK))
    {tests : ℕ → Set Test} (hu : DyadicLevels T e tests) :
    SparseSeparatedTests e tests := by
  intro m L hL H X hh hx hs ρ hr
  obtain ⟨C,hC,h⟩ := dyadic_mark_transfer e T hT hi hp hL hh hx hs hr
  refine ⟨C,hC,fun δ hδ => ?_⟩
  have hl := zero_lt_one.trans hL
  let u := ρ * δ / (4 * L ^ dK)
  have hpos : 0 < u := by unfold u; positivity
  obtain ⟨R,hR,hinput⟩ := annulus_harmonic_bound e (L := 2 * L) (by linarith)
  obtain ⟨M,hM,hbottom⟩ := annulus_harmonic_bound e (L := 4 * L) (by linarith)
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hbottom
  obtain ⟨D,hD,htr⟩ := h δ hδ 1 zero_lt_one
  obtain ⟨J,hJ,hfam⟩ := hu m L hL H X hh hx hs D hD M R u hM hR hpos
  obtain ⟨d⟩ := parameters_exist hJ (by positivity : 0 < 2 * (M+1)) hR hpos
  obtain ⟨a,b,ha,hb,hab,hslow,hL'⟩ := hfam d
  have ht := (subpower_div_dyadic
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp hb) hslow).1
  obtain ⟨_,_,hpieces⟩ := hT.dyadic_mass (by norm_num : (0 : ℝ) < 5/4)
    (fun n p hpn => by
      rw [normN, Complex.norm_natCast]
      exact ⟨(hp n p hpn).1,(hp n p hpn).2.2⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hpieces
  filter_upwards [htr a b ha hb hab hslow, hL', hab, hx.eventually hinput,
    hx.eventually (eventually_gt_atTop 0), ht.eventually (eventually_ge_atTop Y),
    hb.eventually (eventually_ge_atTop N), hb.eventually (eventually_gt_atTop 0)]
    with j htr' hfamily hj hmass hX hy hn hb'
  intro A hA hsep w hw
  by_contra! hden
  obtain ⟨i,hI,F,hF,hout,hlocal,_,_,hvar,hpair⟩ :=
    htr' A hA hsep hden.le (tests m) w hw
  have hloc : LocalPieces e (tests m) (H j) F := by
    intro r hrr z
    rcases hlocal r hrr z with hz|⟨y,c,hc,hy⟩
    · exact Or.inl hz
    · exact Or.inr ⟨y.val,c,w y,hc,hy⟩
  have henergy := (energy_on_window F _ hout hF).trans hmass
  have hfam' := hfamily i hI F hF hout henergy hloc
  have hib := (Finset.mem_Ico.mp hI).2.trans_le hj
  let Z := X j / ((2^i : ℕ) : ℝ)
  have hZ : X j / ((2 ^ b j : ℕ) : ℝ) ≤ Z :=
    div_le_div_of_nonneg_left hX.le (by positivity)
      (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hib.le))
  have hv := hvar Z hZ
  rw [one_pow] at hv
  let I := Finset.Ico (b j) (D * b j)
  have hne : I.Nonempty := Finset.nonempty_Ico.mpr
    (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hD hb')
  have hdis : ∀ p ∈ T (2^i), ∀ q ∈ dyadicRange T D (b j), Ideal.span {q} ≠ Ideal.span {p} := by
    intro p hpi q hq heq
    unfold dyadicRange at hq
    obtain ⟨k,hk,hqk⟩ := Finset.mem_biUnion.mp hq
    have he := (dyadic_ideal_unique T hi hp i k p hpi q hqk heq.symm).1
    exact hib.not_ge ((Finset.mem_Ico.mp hk).1.trans_eq he.symm)
  exact (not_lt_of_ge hpair) (pieces_lowered_lt (Q := fun k => T (2^k)) (d := d) hne
    (fun k hk => (hN k (hn.trans (Finset.mem_Ico.mp hk).1)).1)
    (dyadic_pairwise T hi hp I) (fun p hpi => (hp _ p hpi).1) (dyadic_prime T hp I) hdis
    hM.le hR (by omega : 1 ≤ J) (hY Z (hy.trans hZ)) hv hout henergy hfam')

end SarnakK.PrimeTransfer
