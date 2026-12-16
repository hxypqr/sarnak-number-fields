module

public import SarnakK.TerminalExpansion
public import SarnakK.CommonDenominator

/-!
# Terminal graphs of labelled comparisons
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Overlap ColourMatrix OrbitOrders Matrix
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

abbrev Arcs (I P : Finset (𝓞 K)) := Finset ((↥I × ↥P) × (↥I × ↥P))

/-- The first label q acts on the source polynomial and the second
label p on the target. Thus locations obey p x ≈ q y. -/
structure Network {I P : Finset (𝓞 K)} (G : Arcs I P) (S : Finset (𝓞 K)) (t : ℝ) : Prop where
  prime : ∀ p ∈ P, Prime (Ideal.span {p})
  injective : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P
  unique : ∀ a b c, (a,b) ∈ G → (a,c) ∈ G → b.2.val = c.2.val → b = c
  symmetric : ∀ a b, (a,b) ∈ G → (b,a) ∈ G
  distinct : ∀ a b, (a,b) ∈ G → rationalBelow a.2.val ≠ rationalBelow b.2.val
  subset : S ⊆ I
  nonempty : S.Nonempty
  pos : 0 < t
  degree : ∀ x ∈ S, t * (P.card:ℝ)^2 / 2 ≤ ((outgoing G (fun a => a.1.val) S x).card:ℝ)

variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t : ℝ}

omit [NumberField K] in
theorem Network.row_card (h : Network G S t) (x : 𝓞 K) :
    (primeRow G S x).card = (outgoing G (fun a => a.1.val) S x).card := by
  apply Finset.card_image_iff.mpr
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨hab,ha⟩ := Finset.mem_filter.mp hab
  obtain ⟨hcd,hc⟩ := Finset.mem_filter.mp hcd
  have hac : a = c := Prod.ext (Subtype.ext (ha.trans hc.symm))
    (Subtype.ext (congrArg Prod.fst he))
  subst c
  exact Prod.ext rfl (h.unique a b d (Finset.mem_filter.mp hab).1 (Finset.mem_filter.mp hcd).1
    (congrArg Prod.snd he))

omit [NumberField K] in
theorem Network.row_labels (h : Network G S t) (x : 𝓞 K) (_ : x ∈ S) (f)
    (hf : f ∈ primeRow G S x) :
    f.1 ∈ P ∧ f.2 ∈ P ∧ rationalBelow f.1 ≠ rationalBelow f.2 ∧ primeGo G S x f ∈ S := by
  exact walkRow_transfer G (fun a => a.1.val) (fun a => a.2.val) S
    (fun _ f y => f.1 ∈ P ∧ f.2 ∈ P ∧ rationalBelow f.1 ≠ rationalBelow f.2 ∧ y ∈ S)
    (fun a b hab _ hb => ⟨a.2.property,b.2.property,h.distinct _ _ hab,hb⟩) x f hf

omit [NumberField K] in
theorem Network.row_degree (h : Network G S t) (x : 𝓞 K) (hx : x ∈ S) :
    t * (P.card:ℝ)^2 / 2 ≤ ((primeRow G S x).card:ℝ) := by
  rw [h.row_card]
  exact h.degree x hx

def reach (G : Arcs I P) (S : Finset (𝓞 K)) (o : 𝓞 K) :=
  S.filter fun x => Relation.ReflTransGen (joins (rowEdge S (primeRow G S) (primeGo G S))) o x

variable {o : 𝓞 K}

omit [NumberField K] in
theorem reach_ne (G : Arcs I P) (ho : o ∈ S) : (reach G S o).Nonempty :=
  ⟨o,Finset.mem_filter.mpr ⟨ho,.refl⟩⟩

omit [NumberField K] in
theorem Network.reach_outgoing (h : Network G S t) {x : 𝓞 K} (hx : x ∈ reach G S o) :
    outgoing G (fun a => a.1.val) (reach G S o) x =
      outgoing G (fun a => a.1.val) S x := by
  ext ⟨⟨a,q⟩,⟨b,p⟩⟩
  simp only [outgoing,induced,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hab,ha,hb⟩,he⟩
    exact ⟨⟨hab,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp hb).1⟩,he⟩
  rintro ⟨⟨hab,ha,hb⟩,rfl⟩
  have he := prime_row_edge h.row_card a b p q hab ha hb
  exact ⟨⟨hab,hx,Finset.mem_filter.mpr ⟨hb,(Finset.mem_filter.mp hx).2.tail
    ⟨p.val,q.val,he⟩⟩⟩,rfl⟩

omit [NumberField K] in
theorem volume_degree {A : Finset (𝓞 K)} {d : ℝ}
    (h : ∀ x ∈ A, d ≤ ((outgoing G (fun a => a.1.val) A x).card:ℝ)) :
    (A.card:ℝ)*d ≤ ((induced G (fun a => a.1.val) A).card:ℝ) := by
  have hsum : ∑ x ∈ A, (outgoing G (fun a => a.1.val) A x).card =
      (induced G (fun a => a.1.val) A).card := by
    simp only [outgoing,Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _f ∈ induced G (fun a => a.1.val) A, 1 := by
        exact Finset.sum_congr rfl (fun f hf => by simp [(Finset.mem_filter.mp hf).2.1])
      _ = _ := by simp
  rw [← hsum,Nat.cast_sum,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum h


/-- The form of the expansion estimate needed here. Uniformity is
required only up to the determinant bound, including b = 1. -/
def QuotientSpread (G : Arcs I P) (t D U : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b → (b:ℝ) ≤ D →
  ∀ H : Subgroup (labelRing K b)ˣ, ∀ ξ : ↥I → (labelRing K b)ˣ ⧸ H,
    ∀ E ⊆ G, (∀ x y p q, ((x,q),(y,p)) ∈ E →
      QuotientGroup.mk' H (labelUnit b q.val) * ξ x =
      QuotientGroup.mk' H (labelUnit b p.val) * ξ y) →
    ∀ B ⊆ I, B.Nonempty →
    (∀ x ∈ B, t/4 * (P.card:ℝ)^2 ≤ ((outgoing E (fun a => a.1.val) B x).card:ℝ)) →
      (Nat.card ((labelRing K b)ˣ ⧸ H):ℝ) ≤ U * B.card

variable {D U : ℝ}

theorem Network.reach_volume (h : Network G S t) (ho : o ∈ S)
    (hD : 1 ≤ D) (hQ : QuotientSpread G t D U) :
    1 ≤ U * (reach G S o).card ∧
      (reach G S o).card * (t * (P.card:ℝ)^2 / 2) ≤
        ((induced G (fun a => a.1.val) (reach G S o)).card:ℝ) := by
  have hdeg (x) (hx : x ∈ reach G S o) :
      t * (P.card:ℝ)^2 / 2 ≤ ((outgoing G (fun a => a.1.val) (reach G S o) x).card:ℝ) := by
    rw [h.reach_outgoing hx]
    exact h.degree x (Finset.mem_filter.mp hx).1
  refine ⟨?_,volume_degree hdeg⟩
  let H : Subgroup (labelRing K 1)ˣ := ⊤
  have hf : Finite (labelRing K 1)ˣ := residue_units_finite K (by decide)
  have he := hQ 1 one_pos (by simpa using hD) H (fun _ => 1) G (Finset.Subset.refl _)
    (fun _ _ _ _ _ => by rw [mul_one,mul_one]; exact QuotientGroup.eq.mpr (Subgroup.mem_top _)) _
    ((Finset.filter_subset _ _).trans h.subset) (reach_ne G ho)
    (fun x hx => le_trans (by nlinarith [mul_nonneg h.pos.le (sq_nonneg (P.card:ℝ))])
      (hdeg x hx))
  exact (show (1:ℝ) ≤ Nat.card ((labelRing K 1)ˣ ⧸ H) by
    exact_mod_cast (Nat.card_pos (α := (labelRing K 1)ˣ ⧸ H))).trans he


open Frequency MeasureTheory

/-- Compression and twisting are carried out on the same ambient
data for every surviving graph and every admissible denominator. -/
theorem quotientSpread_of_edges {Ω J : Type} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {Y C W e : ℝ} (hY : 0 < Y) (hN : 0 < (P.card:ℝ)) (ht : 0 < t)
    (hsmall : 2 * ((1/Y) * (2 * e^2) * W) ≤ t/4)
    (R : EdgeData μ J G Y P.card C W e)
    (hinput : ∀ b : ℕ, 0 < b → (b:ℝ) ≤ D →
      ∀ H : Subgroup (labelRing K b)ˣ, ∃ g : J → (labelRing K b)ˣ ⧸ H,
        (∀ p : ↥P, g (R.embed p) = QuotientGroup.mk' H (labelUnit b p.val)) ∧
        ∀ a : ↥I → (labelRing K b)ˣ ⧸ H, TwistInput R a g) :
    QuotientSpread G t D (8*C/Y/t) := by
  intro b hb hD H ξ E he hξ B hB hne hmin
  obtain ⟨g,hg,hg'⟩ := hinput b hb hD H
  have : Finite (labelRing K b)ˣ := residue_units_finite K hb
  let : Fintype ((labelRing K b)ˣ ⧸ H) := Fintype.ofFinite _
  have hT : TwistData (restrictEdges R he) ξ g := by
    refine ⟨?_,?_⟩
    · exact ⟨(hg' ξ).prime,(hg' ξ).pairInt,(hg' ξ).densityInt,(hg' ξ).separated⟩
    intro x y p q hxy
    change g (R.embed q) * ξ x = g (R.embed p) * ξ y
    rw [hg,hg]
    exact hξ x y p q hxy
  have h := quotient_expansion _ _ _ hT hY hN hB hne hmin
  let n : ℝ := Nat.card ((labelRing K b)ˣ ⧸ H)
  have hn : 0 < n := Nat.cast_pos.mpr Nat.card_pos
  have ha : t/8 ≤ (C * ((1/Y) * B.card)) / n := by
    rw [mul_div_right_comm]
    unfold n
    linarith only [h,hsmall]
  rw [le_div_iff₀ hn] at ha
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  calc
    _ = 8 * (t/8 * n) := by unfold n; ring
    _ ≤ 8 * (C * ((1/Y) * B.card)) := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ = _ := by ring

end SarnakK.SimLift

namespace SarnakK.SimLift
open NumberField Overlap ColourMatrix OrbitOrders Matrix
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
    {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem factor_count {b : ℕ} (hb : 0 < b) (hD : (b:ℝ) ≤ D) :
    (b.primeFactors.card:ℝ) ≤ Real.log D / Real.log 2 := by
  have hp : (2:ℝ)^b.primeFactors.card ≤ (b:ℝ) := by exact_mod_cast order_factor_count hb
  have h := Real.log_le_log (by positivity) (hp.trans hD)
  rw [Real.log_pow] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr h

/-- The size bound for the orders applies to the whole set S.
The maximizing vertex and the temporarily pruned graph vary with
the homogeneous degree. -/
theorem Network.order_bound (h : Network G S t)
    (hQ : QuotientSpread G t D U) (hU : 0 ≤ U)
    (hc : 2 * (dK:ℝ) * (Real.log D / Real.log 2) * P.card ≤ t * (P.card:ℝ)^2 / 4)
    (hA : ColourMatrix A d) (hd : 0 < d) (hpoly : PolynomialEntries A)
    (u : 𝓞 K → ι → ℝ) (n : 𝓞 K → ℤ)
    (hu : ∀ x ∈ S, n x ≠ 0 ∧ |(n x:ℝ)| ≤ D ∧ IntegralOver (n x) (u x))
    (he : ∀ x ∈ S, ∀ f ∈ primeRow G S x, ∃ z,
      applyReal (A f.1) (u x) - applyReal (A f.2) (u (primeGo G S x f)) = column z) :
    ∀ x ∈ S, 0 < addOrderOf (residue (u x)) ∧
      (addOrderOf (residue (u x)):ℝ) ≤ (loss d:ℝ) * (U * S.card)^2 := by
  obtain ⟨o,ho,b,hb,hdiv,hmax,hc',hord⟩ := maximal_component_rows hA P S
    (primeRow G S) (primeGo G S) h.prime h.injective h.row_labels h.nonempty u n
    (fun x hx => (hu x hx).1) (fun x hx => (hu x hx).2.2) he
  have hD : (b:ℝ) ≤ D := by
    have hn := (hu o ho).1
    have ha : (b:ℝ) ≤ (Int.natAbs (n o):ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hdiv)
    have hh : (Int.natAbs (n o):ℝ) = |(n o:ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact ha.trans (hh.le.trans (hu o ho).2.1)
  have hcost : 2 * (dK:ℝ) * b.primeFactors.card * P.card ≤ t * (P.card:ℝ)^2 / 4 :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (factor_count hb hD) (by positivity)) (Nat.cast_nonneg _)) hc
  obtain ⟨B,hB,hne,hmin,H,hH,ξ,hξ⟩ :=
    component_orbit hA hd hpoly h.prime h.row_card h.row_labels hb hc' u hord he
      h.row_degree hcost
  have hsub : componentEdges G b B ⊆ G := by
    intro f hf
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
  have hq := hQ b hb hD H ξ _ hsub hξ B (hB.trans h.subset) hne hmin
  have hq' := hq.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hB)) hU)
  intro x hx
  have hn := (hu x hx).1
  refine ⟨Nat.pos_of_dvd_of_pos (hu x hx).2.2.order_dvd (by omega),?_⟩
  have ht : addOrderOf (residue (u x)) ≤ loss d * Nat.card ((labelRing K b)ˣ ⧸ H)^2 :=
    (hmax x hx).trans hH
  exact le_trans (by exact_mod_cast ht :
    (addOrderOf (residue (u x)):ℝ) ≤ (loss d:ℝ) * (Nat.card ((labelRing K b)ˣ ⧸ H):ℝ)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq' _) (by positivity))

end SarnakK.SimLift
