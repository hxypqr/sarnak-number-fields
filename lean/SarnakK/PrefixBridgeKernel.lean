module

public import SarnakK.PrefixBridgeExclusion
public import SarnakK.PrefixBridgeGroups
public import SarnakK.IdealMoment

/-!
# The prefix product on the actual residue law

Each composite divisor contributes an unnormalized mark on the
sampled window. Restoring its norm separates the initial divisor
and the first labels by coprimality. The whole fibre sum then
recovers the initial weight times the product of two-label laws.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory CellLaw
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    {q c : Ideal (𝓞 K)}

def initialPrefixWeight (m : A → Ideal (𝓞 K)) (h : ∀ x, c ≤ m x)
    (a : A → ℝ) (z : 𝓞 K ⧸ c) : ℝ :=
  ∑ x, a x * idealMark (h x) z

def prefixCellWeight (P : Labels J I → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ P l)]
    (h : ∀ t, q ≤ P t) (j : ∀ s, J s) (z : 𝓞 K ⧸ q) : ℝ :=
  ∏ s, L (fun i => (0 : 𝓞 K ⧸ P ⟨s,⟨j s,i⟩⟩))
    (fun i => Ideal.Quotient.factor (h ⟨s,⟨j s,i⟩⟩) z)

theorem initialPrefixWeight_mean [Fintype (𝓞 K ⧸ c)] (m : A → Ideal (𝓞 K))
    (h : ∀ x, c ≤ m x) (a : A → ℝ) (ha : ∑ x, a x = 1) :
    (𝔼 z, initialPrefixWeight m h a z) = 1 := by
  unfold initialPrefixWeight
  rw [Finset.expect_sum_comm]
  simp only [← Finset.mul_expect,idealMark_mean,mul_one,ha]

omit [DecidableEq S] [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)] [NumberField K] in
theorem prefixCellWeight_nonneg (P : Labels J I → Ideal (𝓞 K))
    [∀ t, Fintype (𝓞 K ⧸ P t)] [∀ t, Nontrivial (𝓞 K ⧸ P t)]
    (h : ∀ t, q ≤ P t) (j : ∀ s, J s) (z : 𝓞 K ⧸ q) :
    0 ≤ prefixCellWeight P h j z :=
  Finset.prod_nonneg fun _ _ => L_nonneg _ _

omit [DecidableEq S] [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)] [NumberField K] in
theorem prefixCellWeight_unit (P : Labels J I → Ideal (𝓞 K))
    [∀ t, Fintype (𝓞 K ⧸ P t)] (h : ∀ t, q ≤ P t) (j : ∀ s, J s)
    (u : 𝓞 K ⧸ q) (hu : IsUnit u) (z : 𝓞 K ⧸ q) :
    prefixCellWeight P h j (u*z) = prefixCellWeight P h j z := by
  refine Finset.prod_congr rfl fun s _ => ?_
  unfold L
  refine Finset.expect_congr rfl fun i _ => ?_
  unfold first
  simp only [map_mul]
  refine congrArg₂ (· * ·) ?_ (U_mul_invariance i _ _ fun k _ =>
    hu.map (Ideal.Quotient.factor (h ⟨s,⟨j s,k⟩⟩)))
  simp only [hit,(hu.map (Ideal.Quotient.factor (h ⟨s,⟨j s,i⟩⟩))).mul_right_eq_zero]

set_option maxHeartbeats 1600000 in
omit [NumberField K] in
theorem prefixCellWeight_mean (P : Labels J I → Ideal (𝓞 K))
    [∀ t, Fintype (𝓞 K ⧸ P t)] [∀ t, Nontrivial (𝓞 K ⧸ P t)]
    [∀ s j, Nontrivial (I s j)] [Fintype (𝓞 K ⧸ q)]
    (h : ∀ t, q ≤ P t) (hpair : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (j : ∀ s, J s) : (𝔼 z, prefixCellWeight P h j z) = 1 := by
  let Z := fun s k i => 𝓞 K ⧸ P ⟨s,⟨k,i⟩⟩
  let f := fun s (x : ∀ k i, Z s k i) => L (fun i => (0 : Z s (j s) i)) (x (j s))
  have hf (s : S) : (𝔼 x, f s x) = 1 := by
    rw [← expect_resample (f s) (j s)]
    simp only [f,Function.update_self,L_mean,Fintype.expect_const]
  let E := (Ideal.quotientInfRingEquivPiQuotient P hpair).toEquiv.trans
    (splitResidues (fun t => 𝓞 K ⧸ P t))
  let _ : Fintype (𝓞 K ⧸ ⨅ t, P t) := Fintype.ofEquiv _ E.symm
  let g := fun z => ∏ s, f s (E z s)
  have hh : q ≤ ⨅ t, P t := le_iInf h
  calc
    _ = 𝔼 z, g (Ideal.Quotient.factor hh z) := by
      refine Finset.expect_congr rfl fun z _ => ?_
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
    _ = 𝔼 z, g z := uniform_factor_mean _ (Ideal.Quotient.factor_surjective hh) g
    _ = 𝔼 z : (∀ s k i, Z s k i), ∏ s, f s (z s) := Fintype.expect_equiv E _ _ (fun _ => rfl)
    _ = 1 := by rw [expect_prod_coords f]; simp only [hf,Finset.prod_const_one]

set_option maxHeartbeats 2600000 in
theorem TimedSamples.prefix_transfer (h : TimedSamples e Ω R l μ)
    (P : Labels J I → Ideal (𝓞 K)) [∀ t, Fintype (𝓞 K ⧸ P t)]
    (hP : ∀ t, P t ≠ ⊥) (hpair : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (m : A → Ideal (𝓞 K)) (hm : ∀ x, m x ≠ ⊥)
    (hcop : ∀ x t, IsCoprime (m x) (P t))
    (hc : c ≠ ⊥) (hcm : ∀ x, c ≤ m x)
    (hq : q ≠ ⊥) (hqp : ∀ t, q ≤ P t)
    (Q : (A × (∀ s, Σ j, I s j)) → Ideal (𝓞 K)) (hQ : ∀ u, Q u ≠ ⊥) (hQ' : ∀ u, q ≤ Q u)
    (hs : ∀ u s i, i ≠ (u.2 s).2 → Q u ≤ P ⟨s,⟨(u.2 s).1,i⟩⟩)
    (p : ∀ s, J s → ℝ) (a : A → ℝ)
    (D : PrefixBundle e (A × (∀ s, Σ j, I s j)))
    (hw : ∀ u y, D.w u y = quotientWeight P p a u (hs u) (readIdeal e (Q u) (hQ u) y.2))
    (he : ∀ u, Ideal.span {D.d u} = m u.1 * ∏ s, P ⟨s,u.2 s⟩)
    (j : ∀ s, J s) {d : ℝ} (hd : 0 < d)
    (hl : ∀ u ∈ tupleRecords J I A j, d ≤ (Ideal.absNorm (Ideal.span {D.d u}) : ℝ)) :
    ∀ᵐ y ∂μ, (∑ u ∈ tupleRecords J I A j,
      markBase e (D.d u) (timedData K y) * D.w u y) ≤
        ((∏ s, p s (j s)) / d) *
          (initialPrefixWeight m hcm a (readIdeal e c hc y.2) *
            prefixCellWeight P hqp j (readIdeal e q hq y.2)) := by
  have h₀ (x : A) := h.readIdeal_factor hc (hm x) (hcm x)
  have h₁ (t : Labels J I) := h.readIdeal_factor hq (hP t) (hqp t)
  have h₂ (u : (A × (∀ s, Σ j, I s j))) := h.readIdeal_factor hq (hQ u) (hQ' u)
  have h₃ (u : (A × (∀ s, Σ j, I s j))) := h.prefix_mark (fun s => P ⟨s,u.2 s⟩) (hm u.1)
    (fun s => hP _) (fun s => hcop _ _) (fun _ _ hst =>
      hpair (fun eq => hst (congrArg Sigma.fst eq))) (D.ne u) (he u)
  filter_upwards [ae_all_iff.mpr h₀,ae_all_iff.mpr h₁,ae_all_iff.mpr h₂,
    ae_all_iff.mpr h₃] with y h₀ h₁ h₂ h₃
  let z := fun s j i => readIdeal e (P ⟨s,⟨j,i⟩⟩) (hP _) y.2
  let H := fun x => if readIdeal e (m x) (hm x) y.2 = 0 then (Ideal.absNorm (m x) : ℝ) else 0
  simp only [initialPrefixWeight,idealMark,prefixCellWeight,h₀,h₁]
  refine prefixAtom_group_le p (fun s j i => (0 : 𝓞 K ⧸ P ⟨s,⟨j,i⟩⟩)) a z j H _
    (prefixFibreEquiv J I A j)
    (fun u => markBase e (D.d u) (timedData K y))
    (fun u => (Ideal.absNorm (Ideal.span {D.d u}) : ℝ)) (fun u => D.w u y)
    (fun _ _ => markBase_nonneg _ _ _) (fun u _ => D.nonneg u y) ?_ ?_ hd hl
  · intro u
    rw [hw,← h₂,quotientWeight_factor _ _ _ _ _ _ hqp]
    simp only [h₁]
    exact congrArg (prefixAtom p (fun s j i => (0 : 𝓞 K ⧸ P ⟨s,⟨j,i⟩⟩)) a z)
      (prefixFibre_record J I A j u)
  · intro u
    refine (h₃ u.val).trans ?_
    rw [prefixFibre_record J I A j u]
    simp only [H,z,hit,ideal_quotient_card]

set_option maxHeartbeats 1100000 in
def PrefixGroup.ofCells (h : TimedSamples e Ω R l μ)
    (P : Labels J I → Ideal (𝓞 K)) [∀ t, Fintype (𝓞 K ⧸ P t)]
    [∀ t, Nontrivial (𝓞 K ⧸ P t)] [∀ s j, Nontrivial (I s j)]
    [Fintype (𝓞 K ⧸ q)] [Fintype (𝓞 K ⧸ c)]
    (hP : ∀ t, P t ≠ ⊥) (hpair : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (m : A → Ideal (𝓞 K)) (hm : ∀ x, m x ≠ ⊥)
    (hc : c ≠ ⊥) (hcm : ∀ x, c ≤ m x)
    (hq : q ≠ ⊥) (hqp : ∀ t, q ≤ P t) (hcop : IsCoprime c q)
    (Q : (A × (∀ s, Σ j, I s j)) → Ideal (𝓞 K)) (hQ : ∀ u, Q u ≠ ⊥)
    (hQ' : ∀ u, q ≤ Q u)
    (hs : ∀ u s i, i ≠ (u.2 s).2 → Q u ≤ P ⟨s,⟨(u.2 s).1,i⟩⟩)
    (p : ∀ s, J s → ℝ) (hp : ∀ s j, 0 ≤ p s j)
    (a : A → ℝ) (ha : ∑ x, a x = 1)
    (D : PrefixBundle e (A × (∀ s, Σ j, I s j)))
    (hw : ∀ u y, D.w u y = quotientWeight P p a u (hs u) (readIdeal e (Q u) (hQ u) y.2))
    (he : ∀ u, Ideal.span {D.d u} = m u.1 * ∏ s, P ⟨s,u.2 s⟩)
    (j : ∀ s, J s) {d : ℝ} (hd : 0 < d)
    (hl : ∀ u ∈ tupleRecords J I A j, d ≤ (Ideal.absNorm (Ideal.span {D.d u}) : ℝ))
    (W : (𝓞 K ⧸ c) → ℝ) (hk : ∀ z, 0 ≤ W z)
    (hle : ∀ z, W z ≤ initialPrefixWeight m hcm a z)
    (C : Y → ℝ) (hc' : Measurable C) (hu : ∀ y, |C y| ≤ 1)
    (hag : ∀ u ∈ tupleRecords J I A j, D.C u = C) :
    PrefixGroup D (tupleRecords J I A j) μ where
  q := c
  p := q
  hq := hc
  hp := hq
  hc := hcop
  fq := inferInstance
  fp := inferInstance
  G := initialPrefixWeight m hcm a
  W := W
  L := prefixCellWeight P hqp j
  keep := hk
  le := hle
  pos := prefixCellWeight_nonneg P hqp j
  full := initialPrefixWeight_mean m hcm a ha
  mean := prefixCellWeight_mean P hqp hpair j
  coeff := (∏ s, p s (j s)) / d
  nonneg := div_nonneg (Finset.prod_nonneg (fun s _ => hp s (j s))) hd.le
  C := C
  meas := hc'
  bound := hu
  agree := hag
  transfer := h.prefix_transfer P hP hpair m hm
    (fun x t => by
      obtain ⟨u,hu,v,hv,he⟩ := Ideal.isCoprime_iff_exists.mp hcop
      exact Ideal.isCoprime_iff_exists.mpr ⟨u,hcm x hu,v,hqp t hv,he⟩)
    hc hcm hq hqp Q hQ hQ' hs p a D hw he j hd hl

end SarnakK.OrdinaryLaw