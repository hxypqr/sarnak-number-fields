module

public import SarnakK.LabelMultiplicity

/-!
# Two steps through a common labelled middle vertex

Fix a centre u and a label a at u. Count ordered pairs of outgoing
edges from (u,a), reversing the first edge in the symmetric graph.
The two edges must use the very same middle label. The endpoint
colours, on the other hand, are compared only after projection to
the rational primes below the endpoint labels.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical NumberField BigOperators

variable {α V J R : Type} (E : Finset (α × α)) (z : α → V) (p : α → J)
    (S : Finset V)

def middleOutgoing (u : V) (a : J) : Finset (α × α) :=
  (outgoing E z S u).filter fun e => p e.1 = a

def middlePairs (u : V) (a : J) : Finset ((α × α) × (α × α)) :=
  middleOutgoing E z p S u a ×ˢ middleOutgoing E z p S u a

theorem middle_outgoing_sum (P : Finset J) (hp : ∀ b, p b ∈ P) (u : V) :
    (∑ a ∈ P, ((middleOutgoing E z p S u a).card : ℝ)) =
      ((outgoing E z S u).card : ℝ) := by
  have h (a : J) : ((middleOutgoing E z p S u a).card : ℝ) =
      ∑ e ∈ outgoing E z S u, if p e.1 = a then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [middleOutgoing]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [hp]

/-- Cauchy–Schwarz is over the choices of label at a single centre.
The lower degree is measured in the current graph. -/
theorem middle_walk_row (P : Finset J) (hp : ∀ b, p b ∈ P)
    (hN : 0 < (P.card : ℝ)) {t : ℝ} (ht : 0 ≤ t) (u : V)
    (hdeg : t / 2 * (P.card : ℝ) ^ 2 ≤ ((outgoing E z S u).card : ℝ)) :
    t ^ 2 * (P.card : ℝ) ^ 3 / 4 ≤
      ∑ a ∈ P, ((middlePairs E z p S u a).card : ℝ) := by
  let f (a : J) := ((middleOutgoing E z p S u a).card : ℝ)
  have hcs : (∑ a ∈ P, f a) ^ 2 ≤ (P.card : ℝ) * ∑ a ∈ P, f a ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      using Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) f
  have hcard (a : J) : ((middlePairs E z p S u a).card : ℝ) = f a ^ 2 := by
    simp only [middlePairs, Finset.card_product, Nat.cast_mul, f, sq]
  simp_rw [hcard]
  apply le_of_mul_le_mul_left _ hN
  refine le_trans ?_ hcs
  have hl : t / 2 * (P.card : ℝ) ^ 2 ≤ ∑ a ∈ P, f a :=
    hdeg.trans_eq (middle_outgoing_sum E z p S P hp u).symm
  calc
    _ = (t / 2 * (P.card : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 2

theorem middle_walk_lower (U : Finset V) (P : Finset J) (hp : ∀ b, p b ∈ P)
    (hN : 0 < (P.card : ℝ)) {t L : ℝ} (ht : 0 ≤ t)
    (hU : t / 2 * L ≤ (U.card : ℝ))
    (hdeg : ∀ u ∈ U, t / 2 * (P.card : ℝ) ^ 2 ≤ ((outgoing E z S u).card : ℝ)) :
    t ^ 3 * L * (P.card : ℝ) ^ 3 / 8 ≤
      ∑ u ∈ U, ∑ a ∈ P, ((middlePairs E z p S u a).card : ℝ) := by
  calc
    _ = (t / 2 * L) * (t ^ 2 * (P.card : ℝ) ^ 3 / 4) := by ring
    _ ≤ (U.card : ℝ) * (t ^ 2 * (P.card : ℝ) ^ 3 / 4) :=
      mul_le_mul_of_nonneg_right hU (by positivity)
    _ = ∑ _u ∈ U, t ^ 2 * (P.card : ℝ) ^ 3 / 4 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun u hu => middle_walk_row E z p S P hp hN ht u (hdeg u hu)

variable (hz : ∀ b b', z b = z b' → p b = p b' → b = b')
    (htgt : ∀ b d e, (b,d) ∈ E → (b,e) ∈ E → p d = p e → d = e)

include hz in
theorem middle_source {u : V} {a : J} {e f : α × α}
    (he : e ∈ middleOutgoing E z p S u a) (hf : f ∈ middleOutgoing E z p S u a) :
    e.1 = f.1 := by
  obtain ⟨he',ha⟩ := Finset.mem_filter.mp he
  obtain ⟨hf',hb⟩ := Finset.mem_filter.mp hf
  exact hz _ _ ((Finset.mem_filter.mp he').2.trans (Finset.mem_filter.mp hf').2.symm)
    (ha.trans hb.symm)

include hz htgt in
theorem middle_target_inj (u : V) (a : J) :
    Set.InjOn (fun e : α × α => p e.2) ↑(middleOutgoing E z p S u a) := by
  intro e he f hf h
  have he' : e ∈ E := (Finset.mem_filter.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1
  have hf' : f ∈ E := (Finset.mem_filter.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).1
  have hs := middle_source E z p S hz he hf
  exact Prod.ext hs (htgt e.1 e.2 f.2 he' (by rw [hs]; exact hf') h)

include hz htgt in
theorem middle_pairs_cap (P : Finset J) (hp : ∀ b, p b ∈ P) (u : V) (a : J) :
    (middlePairs E z p S u a).card ≤ P.card ^ 2 := by
  have h : (middleOutgoing E z p S u a).card ≤ P.card :=
    Finset.card_le_card_of_injOn (fun e : α × α => p e.2)
      (fun _ _ => hp _) (middle_target_inj E z p S hz htgt u a)
  rw [middlePairs, Finset.card_product, sq]
  exact Nat.mul_le_mul h h

variable [DecidableEq R]

def samePairs (u : V) (a : J) (c : J → R) :=
  (middlePairs E z p S u a).filter fun w => c (p w.1.2) = c (p w.2.2)

def differentPairs (u : V) (a : J) (c : J → R) :=
  (middlePairs E z p S u a).filter fun w => c (p w.1.2) ≠ c (p w.2.2)

include hz htgt in
/-- Once the first target label is fixed, at most D choices of target
label remain for the second edge. Equal labels are included. -/
theorem middle_same_row (P : Finset J) (hp : ∀ b, p b ∈ P)
    (c : J → R) {D : ℕ} (hc : ∀ b ∈ P, (P.filter fun d => c d = c b).card ≤ D)
    (u : V) (a : J) : (samePairs E z p S u a c).card ≤ P.card * D := by
  let F (b : J) := ({b} : Finset J) ×ˢ (P.filter fun d => c d = c b)
  have hF (b : J) (hb : b ∈ P) : (F b).card ≤ D := by
    unfold F
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact hc b hb
  refine le_trans ?_ (show (P.biUnion F).card ≤ P.card * D from
    Finset.card_biUnion_le_card_mul _ _ D hF)
  refine Finset.card_le_card_of_injOn
    (fun w : (α × α) × (α × α) => (p w.1.2, p w.2.2)) ?_ ?_
  · intro w hw
    exact Finset.mem_biUnion.mpr ⟨p w.1.2, hp _, Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨hp _, (Finset.mem_filter.mp hw).2.symm⟩⟩⟩
  · intro w hw v hv he
    obtain ⟨hw₁,hw₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hw).1
    obtain ⟨hv₁,hv₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
    have inj := middle_target_inj E z p S hz htgt u a
    exact Prod.ext (inj hw₁ hv₁ (congrArg Prod.fst he)) (inj hw₂ hv₂ (congrArg Prod.snd he))

include hz htgt in
theorem middle_same_bound (U : Finset V) (P : Finset J) (hp : ∀ b, p b ∈ P)
    (c : J → R) {D : ℕ} (hc : ∀ b ∈ P, (P.filter fun d => c d = c b).card ≤ D)
    {L : ℝ} (hU : (U.card : ℝ) ≤ L) :
    (∑ u ∈ U, ∑ a ∈ P, ((samePairs E z p S u a c).card : ℝ)) ≤
      D * L * (P.card : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _u ∈ U, ∑ _a ∈ P, ((P.card : ℝ) * D) := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun a _ => ?_
      exact_mod_cast middle_same_row E z p S hz htgt P hp c hc u a
    _ = (U.card : ℝ) * (D * (P.card : ℝ) ^ 2) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ L * (D * (P.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = _ := by ring

/-- Keep the ordered edges themselves so that walks can next be
partitioned by their endpoints and by their horizontal sums. -/
def differentWalks (U : Finset V) (P : Finset J) (c : J → R) :=
  (U ×ˢ P).biUnion fun b => differentPairs E z p S b.1 b.2 c

theorem different_walks_card (U : Finset V) (P : Finset J) (c : J → R) :
    ((differentWalks E z p S U P c).card : ℝ) =
      ∑ u ∈ U, ∑ a ∈ P, ((differentPairs E z p S u a c).card : ℝ) := by
  have key (b : V × J) (w : (α × α) × (α × α))
      (hw : w ∈ differentPairs E z p S b.1 b.2 c) :
      (z w.1.1, p w.1.1) = b := by
    have he : w.1 ∈ middleOutgoing E z p S b.1 b.2 :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1
    obtain ⟨ho,hp⟩ := Finset.mem_filter.mp he
    exact Prod.ext (Finset.mem_filter.mp ho).2 hp
  rw [differentWalks, Finset.card_biUnion]
  · rw [Finset.sum_product]
    simp only [Nat.cast_sum]
  · intro b _ b' _ hne
    exact Finset.disjoint_left.mpr fun w hw hw' => hne ((key b w hw).symm.trans (key b' w hw'))

include hz in
theorem different_walk_spec (U : Finset V) (P : Finset J) (c : J → R)
    {e f : α × α} (hw : (e,f) ∈ differentWalks E z p S U P c) :
    e ∈ induced E z S ∧ f ∈ induced E z S ∧ e.1 = f.1 ∧
    z e.1 ∈ U ∧ p e.1 ∈ P ∧ c (p e.2) ≠ c (p f.2) := by
  obtain ⟨⟨u,a⟩,hb,h⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨hu,ha⟩ := Finset.mem_product.mp hb
  obtain ⟨hp,hc⟩ := Finset.mem_filter.mp h
  obtain ⟨he,hf⟩ := Finset.mem_product.mp hp
  have hs := middle_source E z p S hz he hf
  obtain ⟨ho,hpa⟩ := Finset.mem_filter.mp he
  obtain ⟨he',hzu⟩ := Finset.mem_filter.mp ho
  exact ⟨he', (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
    hs, hzu.symm ▸ hu, hpa.symm ▸ ha, hc⟩

include hz htgt in
theorem middle_different_lower (U : Finset V) (P : Finset J) (hp : ∀ b, p b ∈ P)
    (c : J → R) {D : ℕ} (hc : ∀ b ∈ P, (P.filter fun d => c d = c b).card ≤ D)
    (hN : 0 < (P.card : ℝ)) {t L : ℝ} (ht : 0 ≤ t)
    (hU : t / 2 * L ≤ (U.card : ℝ)) (hL : (U.card : ℝ) ≤ L)
    (hdeg : ∀ u ∈ U, t / 2 * (P.card : ℝ) ^ 2 ≤ ((outgoing E z S u).card : ℝ)) :
    t ^ 3 * L * (P.card : ℝ) ^ 3 / 8 - D * L * (P.card : ℝ) ^ 2 ≤
      ((differentWalks E z p S U P c).card : ℝ) := by
  have hsplit (u : V) (a : J) :
      ((middlePairs E z p S u a).card : ℝ) = ((samePairs E z p S u a c).card : ℝ) +
        ((differentPairs E z p S u a c).card : ℝ) := by
    symm
    simpa only [samePairs, differentPairs, Ne, Finset.sum_const, nsmul_eq_mul, mul_one]
      using Finset.sum_filter_add_sum_filter_not (middlePairs E z p S u a)
        (fun w => c (p w.1.2) = c (p w.2.2)) (fun _ => (1 : ℝ))
  have hall := middle_walk_lower E z p S U P hp hN ht hU hdeg
  have hsame := middle_same_bound E z p S hz htgt U P hp c hc hL
  simp only [hsplit, Finset.sum_add_distrib] at hall
  rw [different_walks_card]
  linarith only [hall, hsame]

variable {K X : Type} [Field K] [NumberField K] [Fintype X] {A P : Finset (𝓞 K)}

/-- The estimate applies after arbitrary deletions from the prime
graph. Keep the original number of prime elements in the bound. -/
theorem prime_middle_walks (v : ↥A × ↥P → X → ℂ) (m : X → 𝓞 K)
    {Q h r τ : ℝ} {H : ℕ} (hr : 0 < r)
    (hgap : 4 * Q * h < r * H) (hsep : SeparatedCentres A H)
    (hprime : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P)
    (hp : ∀ q ∈ P, ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hl : ∀ q ∈ P, ∀ φ : K →+* ℂ, r ≤ ‖φ (q : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((a.2.val * m x : 𝓞 K) : K) - φ (a.1.val : K)‖ ≤ h)
    (G : Finset ((↥A × ↥P) × (↥A × ↥P))) (hG : G ⊆ primeEdges v τ)
    (B U : Finset (𝓞 K)) (hN : 0 < (P.card : ℝ)) {t L : ℝ} (ht : 0 ≤ t)
    (hU : t / 2 * L ≤ (U.card : ℝ)) (hL : (U.card : ℝ) ≤ L)
    (hdeg : ∀ u ∈ U, t / 2 * (P.card : ℝ) ^ 2 ≤
      ((outgoing G (fun a => a.1.val) B u).card : ℝ)) :
    t ^ 3 * L * (P.card : ℝ) ^ 3 / 8 - Module.finrank ℚ K * L * (P.card : ℝ) ^ 2 ≤
      ((differentWalks G (fun a => a.1.val) (fun a => a.2.val) B U P rationalBelow).card : ℝ) := by
  let q : ↥A × ↥P → 𝓞 K := fun a => a.2.val
  let i : ↥A × ↥P → 𝓞 K := fun a => a.1.val
  have hu : UniqueTargets v q := by
    refine unique_of_spacing q i m hr hgap (fun a => hp _ a.2.property)
      (fun a => hl _ a.2.property) ?_ ?_ hs
    · exact fun a b he hf => Prod.ext (Subtype.ext hf) (Subtype.ext he)
    · exact fun b d => hsep _ b.1.property _ d.1.property
  have ha : G ⊆ active v := fun e he =>
    ((graph_spec (v := v) (lab := fun a => rationalBelow a.2.val)
      (τ := τ) (e := e)).mp (hG he)).1
  exact middle_different_lower G i q B
    (fun _ _ he hf => Prod.ext (Subtype.ext he) (Subtype.ext hf))
    (fun b d e hd he => hu b d e (ha hd) (ha he)) U P (fun a => a.2.property)
    rationalBelow (D := Module.finrank ℚ K)
    (fun _ hb => rational_fibre_bound P hprime hinj hb) hN ht hU hL hdeg

end SarnakK.Overlap
