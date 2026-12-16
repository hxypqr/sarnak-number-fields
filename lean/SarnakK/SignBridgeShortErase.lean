module

public import SarnakK.SignBridgeShort
public import SarnakK.SignBridgeProduct

/-!
# Deleting the top mark on the shorter dyadic side

The test dictionary can be selected after the short scale. Uniformity
in its cardinality and mesh comes from a common concentration threshold.
There is no lower bound on the number of eligible alignments.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Filter Topology PrimeTransfer Hecke
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def PlainRemoval (e : Coordinates K) (H : ℕ) (T A : Finset (𝓞 K))
    (z : ModRing K H) {J : Type} (D : J → ↥(cube e H) → ℂ) (η W δ : ℝ) : Prop :=
  AlignedRemoval e H T A (Ideal.span {(H : 𝓞 K)}) z (fun _ _ => 1)
    (fun _ => productWords D) (2*η) W δ

set_option maxHeartbeats 1500000 in
theorem plain_removal (e : Coordinates K) {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ}
    (reg : RegularWindows A W) {H : ℕ} (hH : 0 < H)
    {T : Finset (𝓞 K)} [Nonempty ↥T]
    [∀ y : ↥T, Fintype (𝓞 K ⧸ Ideal.span ({y.val} : Set (𝓞 K)))]
    {L c : ℝ} (ht : TopCap e H T L c)
    {J : Type} [Fintype J] [Nonempty J]
    {S : Set (↥(cube e H) → ℝ)} {D : J → ↥(cube e H) → ℂ}
    {η ε δ : ℝ} (hD : WordNet S D η) (hη : 0 ≤ η) (he : 0 < ε) (he' : ε ≤ 1)
    (hδ : 0 < δ) (hsize : Concentrates T.card (Fintype.card (J × J)) ε)
    (hsmall : (L+c+1)*(4*ε+2*η) ≤ δ) :
    ∀ᶠ X in atTop, ∀ z, PlainRemoval e H T (A X) z D η (W X) δ := by
  have : Finite (ModRing K H) := modRing_finite K hH
  let _ := Fintype.ofFinite (ModRing K H)
  refine eventually_all.mpr fun z => ?_
  let q := Ideal.span ({(H : 𝓞 K)} : Set (𝓞 K))
  have ha : q ≤ Ideal.span ({(H : 𝓞 K)} : Set (𝓞 K)) := le_rfl
  have h := delete_marked_tests reg e hH T q ht.side ht.distinct ht.nonzero
    ht.pos ht.packing ht.cap ht.count
    (alignmentDensity ha z) (alignmentDensity_nonneg ha z) (alignmentDensity_mean ha z)
    (fun _ _ => 1) (fun _ => productWords D)
    (G:=1) (fun _ _ => by simp) (fun _ => hD.product_bounded)
    zero_lt_one (by positivity : 0 ≤ 2*η) he he' hδ hsize.1 hsize.2
  filter_upwards [h] with X hX φ hφ
  have hm := hX φ (fun n hn hn' => hφ n
    (Finset.mem_filter.mpr ⟨hn,alignmentDensity_mem ha z n hn'⟩))
  rw [alignmentDensity_sum] at hm
  rw [mul_add δ,mul_comm δ ((A X).card : ℝ)]
  simp only [mul_one] at hm
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)) le_rfl)

set_option maxHeartbeats 1500000 in
theorem lowered_removal (e : Coordinates K) (Q : BallSupply K) (r k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, P ≤ 2^(r*bandIndex P) * 2^m →
    ∀ {J : Type} [Fintype J] [Nonempty J] {S : Set (↥(cube e (2^m)) → ℝ)}
      {D : J → ↥(cube e (2^m)) → ℂ}, WordNet S D (wordMesh P) →
      (Fintype.card J : ℝ) ≤ (P:ℝ)^k →
    ∀ {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ}, RegularWindows A W →
      ∀ᶠ X in atTop, ∀ z, PlainRemoval e (2^m) (Q.T P) (A X) z D (wordMesh P) (W X) δ := by
  obtain ⟨c,hc,ht⟩ := lowered_caps e Q r
  filter_upwards [ht,concentration_thresholds Q.lower r k hc zero_lt_one hδ,
    eventually_atTop.mpr Q.nonempty_tail] with P hp hs hne
  intro m hm J _ _ S D hD hj A W reg
  let _ : ∀ y : ↥(Q.T P), Fintype (𝓞 K ⧸ Ideal.span ({y.val} : Set (𝓞 K))) := Q.single P
  obtain ⟨a,_,ha,ha',_,_,h₁,_,h₂,_⟩ := hs
  refine plain_removal e reg (by positivity) (hp m hm) hD (wordMesh_nonneg _) ha ha' hδ
    (h₁.mono le_rfl (product_card hj) ha.le) ?_
  refine (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (by positivity) (mul_nonneg (by norm_num) (wordMesh_nonneg _)))).trans h₂
  have hg := auxiliaryCeiling_one dK r P
  nlinarith only [hc,hg,mul_nonneg hc.le (sub_nonneg.mpr hg),sq_nonneg (auxiliaryCeiling dK r P),
    mul_nonneg hc.le (sq_nonneg (auxiliaryCeiling dK r P))]

end SarnakK.OrdinaryLaw
