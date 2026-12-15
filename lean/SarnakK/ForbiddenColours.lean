module

public import SarnakK.PrimeGraph

/-!
# Marking rational colours in the horizontal exclusion argument

For each form retain the colours of one offending product. The
interpolation input is explicit: for a fixed form no two offending
products can have disjoint colours. We then charge the actual element
labels above those colours and all edges using either such label in
the row at the vertex in question.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical NumberField BigOperators

variable {ι B : Type}

/-- The family of offending products may be infinite. Only the list of
forms and the colour support of each individual product need be finite. -/
theorem forbidden_colours (F : Finset ι) (col : B → Finset ℕ) (bad : ι → B → Prop)
    {r : ℕ} (hsize : ∀ k ∈ F, ∀ b, bad k b → (col b).card ≤ r)
    (hpair : ∀ k ∈ F, ∀ b c, bad k b → bad k c → ¬ Disjoint (col b) (col c)) :
    ∃ C : Finset ℕ, C.card ≤ r * F.card ∧
      ∀ k ∈ F, ∀ b, Disjoint (col b) C → ¬ bad k b := by
  have pick (k : ι) : ∃ S : Finset ℕ, S.card ≤ r ∧
      (k ∈ F → ∀ b, Disjoint (col b) S → ¬ bad k b) := by
    by_cases h : k ∈ F ∧ ∃ b, bad k b
    · obtain ⟨hk,b,hb⟩ := h
      exact ⟨col b, hsize k hk b hb, fun _ c hc hbad => hpair k hk c b hbad hb hc⟩
    · exact ⟨∅, by simp, fun hk b _ hb => h ⟨hk,b,hb⟩⟩
  choose S hs hit using pick
  refine ⟨F.biUnion S, ?_, ?_⟩
  · rw [Nat.mul_comm r]
    exact Finset.card_biUnion_le_card_mul _ _ r (fun k _ => hs k)
  · intro k hk b hd
    apply hit k hk b
    exact Finset.disjoint_left.mpr fun c hc hck =>
      Finset.disjoint_left.mp hd hc (Finset.mem_biUnion.mpr ⟨k,hk,hck⟩)

/-- Count available integral forms using a box of coefficient height H. -/
theorem bounded_forms_card {n H : ℕ} (F : Finset (Fin n → ℤ))
    (hF : ∀ k ∈ F, ∀ i, |k i| ≤ (H : ℤ)) : F.card ≤ (2 * H + 1) ^ n := by
  have h (k : ↥F) (i : Fin n) : 0 ≤ k.val i + (H : ℤ) ∧
      k.val i + (H : ℤ) ≤ (2 : ℤ) * H := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hF _ k.property i)
    omega
  let f (k : ↥F) (i : Fin n) : Fin (2 * H + 1) :=
    ⟨(k.val i + (H : ℤ)).toNat, by have := h k i; omega⟩
  have hf : Function.Injective f := by
    intro k l he
    apply Subtype.ext
    funext i
    have he' : (k.val i + (H : ℤ)).toNat = (l.val i + (H : ℤ)).toNat :=
      congrArg Fin.val (congrFun he i)
    have hk := h k i
    have hl := h l i
    omega
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

variable {K : Type} [Field K] [NumberField K]

/-- A list of factors records multiplicity, while its rational colours
are counted only once. -/
def labelColours : List (𝓞 K) → Finset ℕ
  | [] => ∅
  | q :: qs => insert (rationalBelow q) (labelColours qs)

omit [NumberField K] in
theorem labelColours_card (qs : List (𝓞 K)) : (labelColours qs).card ≤ qs.length := by
  induction qs with
  | nil => simp [labelColours]
  | cons q qs ih =>
    rw [labelColours, List.length_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

omit [NumberField K] in
theorem labelColours_avoid (qs : List (𝓞 K)) (C : Finset ℕ)
    (h : ∀ q ∈ qs, rationalBelow q ∉ C) : Disjoint (labelColours qs) C := by
  induction qs with
  | nil => simp [labelColours]
  | cons q qs ih =>
    have hs := ih (fun p hp => h p (by simp [hp]))
    rw [labelColours]
    refine Finset.disjoint_left.mpr fun c hc hc' => ?_
    rcases Finset.mem_insert.mp hc with he | hc
    · exact h q (by simp) (he ▸ hc')
    · exact Finset.disjoint_left.mp hs hc hc'

def markedLabels (P : Finset (𝓞 K)) (C : Finset ℕ) : Finset (𝓞 K) :=
  P.filter fun q => rationalBelow q ∈ C

/-- A colour not represented in P contributes nothing. The other
fibres use the fundamental identity for primes of K above a rational prime. -/
theorem markedLabels_card (P : Finset (𝓞 K)) (C : Finset ℕ)
    (hprime : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P) :
    (markedLabels P C).card ≤ C.card * Module.finrank ℚ K := by
  let fibre (a : ℕ) := P.filter fun q => rationalBelow q = a
  have hf (a : ℕ) (_ : a ∈ C) : (fibre a).card ≤ Module.finrank ℚ K := by
    by_cases ha : (fibre a).Nonempty
    · obtain ⟨q,hq⟩ := ha
      obtain ⟨hp,he⟩ := Finset.mem_filter.mp hq
      rw [← he]
      exact rational_fibre_bound P hprime hinj hp
    · exact (Nat.eq_zero_of_not_pos (fun h => ha (Finset.card_pos.mp h))).trans_le
        (Nat.zero_le _)
  have hsub : markedLabels P C ⊆ C.biUnion fibre := by
    intro q hq
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨rationalBelow q,hc,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ hf)

variable {α V X : Type}

def markedRow (E : Finset (α × α)) (z : α → V) (p : α → 𝓞 K)
    (S : Finset V) (x : V) (C : Finset ℕ) :=
  (outgoing E z S x).filter fun e =>
    rationalBelow (p e.1) ∈ C ∨ rationalBelow (p e.2) ∈ C

omit [NumberField K] in
/-- With the source centre fixed, the ordered pair of element labels
specifies the entire edge. Count both positions of a marked label. -/
theorem markedRow_bound [Fintype α] [Fintype X] {v : α → X → ℂ}
    (E : Finset (α × α)) (he : E ⊆ active v) (z : α → V) (p : α → 𝓞 K)
    (hz : ∀ a b, z a = z b → p a = p b → a = b) (ht : UniqueTargets v p)
    (P : Finset (𝓞 K)) (hP : ∀ a, p a ∈ P) (S : Finset V) (x : V) (C : Finset ℕ) :
    (markedRow E z p S x C).card ≤ 2 * P.card * (markedLabels P C).card := by
  let M := markedLabels P C
  calc
    _ ≤ ((M ×ˢ P) ∪ (P ×ˢ M)).card := by
      refine Finset.card_le_card_of_injOn (fun e : α × α => (p e.1,p e.2)) ?_ ?_
      · intro e he'
        rcases (Finset.mem_filter.mp he').2 with h | h
        · exact Finset.mem_union.mpr (.inl (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hP _,h⟩,hP _⟩))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_product.mpr
            ⟨hP _,Finset.mem_filter.mpr ⟨hP _,h⟩⟩))
      · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
        obtain ⟨hab',ha⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hab).1
        obtain ⟨hcd',hc⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hcd).1
        have hac : a = c := hz a c (ha.trans hc.symm) (congrArg Prod.fst heq)
        subst c
        exact Prod.ext rfl (ht a b d (he (Finset.mem_filter.mp hab').1)
          (he (Finset.mem_filter.mp hcd').1) (congrArg Prod.snd heq))
    _ ≤ (M ×ˢ P).card + (P ×ˢ M).card := Finset.card_union_le _ _
    _ = _ := by
      rw [Finset.card_product, Finset.card_product]
      unfold M
      ring

/-- The test at the opposite endpoint uses its own forbidden set. -/
def markedEither (E : Finset (α × α)) (z : α → V) (p : α → 𝓞 K)
    (S : Finset V) (C : V → Finset ℕ) :=
  (induced E z S).filter fun e =>
    (rationalBelow (p e.1) ∈ C (z e.1) ∨ rationalBelow (p e.2) ∈ C (z e.1)) ∨
    (rationalBelow (p e.2) ∈ C (z e.2) ∨ rationalBelow (p e.1) ∈ C (z e.2))

omit [NumberField K] in
/-- When marks depend on the vertex, control the total deletion by
reversing edges. A row bound at the source need not hold at the target. -/
theorem markedEither_bound (E : Finset (α × α)) (z : α → V) (p : α → 𝓞 K)
    (S : Finset V) (C : V → Finset ℕ) (hs : ∀ a b, (a,b) ∈ E → (b,a) ∈ E)
    {L : ℕ} (hrow : ∀ x ∈ S, (markedRow E z p S x (C x)).card ≤ L) :
    (markedEither E z p S C).card ≤ 2 * (S.card * L) := by
  let R := S.biUnion fun x => markedRow E z p S x (C x)
  have hr : R.card ≤ S.card * L := Finset.card_biUnion_le_card_mul _ _ _ hrow
  have hsub : markedEither E z p S C ⊆ R ∪ R.image Prod.swap := by
    rintro ⟨a,b⟩ he
    obtain ⟨he',hc⟩ := Finset.mem_filter.mp he
    obtain ⟨hab,ha,hb⟩ := Finset.mem_filter.mp he'
    rcases hc with hc | hc
    · exact Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr
        ⟨z a,ha,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he',rfl⟩,hc⟩⟩))
    · have hba : (b,a) ∈ induced E z S := Finset.mem_filter.mpr ⟨hs a b hab,hb,ha⟩
      have hm : (b,a) ∈ R := Finset.mem_biUnion.mpr
        ⟨z b,hb,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hba,rfl⟩,hc⟩⟩
      exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨(b,a),hm,rfl⟩))
  rw [two_mul]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add hr (Finset.card_image_le.trans hr)))

variable [Fintype X] {A P : Finset (𝓞 K)} (v : ↥A × ↥P → X → ℂ)

/-- Mark at most two colours per form. The predicate on the product
can express the approximation to the horizontal polynomial at x.
The remaining premise is the disjoint-colour exclusion for each form. -/
theorem forbid_prime_products (m : X → 𝓞 K) {Q h r : ℝ} {H : ℕ}
    (hr : 0 < r) (hgap : 4 * Q * h < r * H) (hsep : SeparatedCentres A H)
    (hprime : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P)
    (hp : ∀ q ∈ P, ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hl : ∀ q ∈ P, ∀ φ : K →+* ℂ, r ≤ ‖φ (q : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((a.2.val * m x : 𝓞 K) : K) - φ (a.1.val : K)‖ ≤ h)
    (τ : ℝ) (S : Finset (𝓞 K)) (x : 𝓞 K) (F : Finset ι) (bad : ι → 𝓞 K → Prop)
    (hpair : ∀ k ∈ F, ∀ a b : List (𝓞 K),
      a.length ∈ Finset.Icc 1 2 → (∀ q ∈ a, q ∈ P) → bad k a.prod →
      b.length ∈ Finset.Icc 1 2 → (∀ q ∈ b, q ∈ P) → bad k b.prod →
      ¬ Disjoint (labelColours a) (labelColours b)) :
    ∃ C : Finset ℕ, C.card ≤ 2 * F.card ∧
      (markedLabels P C).card ≤ 2 * F.card * Module.finrank ℚ K ∧
      (markedRow (primeEdges v τ) (fun a => a.1.val) (fun a => a.2.val) S x C).card ≤
        2 * P.card * (2 * F.card * Module.finrank ℚ K) ∧
      ∀ k ∈ F, ∀ a : List (𝓞 K), a.length ∈ Finset.Icc 1 2 →
        (∀ q ∈ a, q ∈ P) → (∀ q ∈ a, q ∉ markedLabels P C) → ¬ bad k a.prod := by
  let offend (k : ι) (a : List (𝓞 K)) :=
    a.length ∈ Finset.Icc 1 2 ∧ (∀ q ∈ a, q ∈ P) ∧ bad k a.prod
  obtain ⟨C,hC,hit⟩ := forbidden_colours F labelColours offend (r := 2)
    (fun _ _ a ha => (labelColours_card a).trans (Finset.mem_Icc.mp ha.1).2)
    (fun k hk a b ha hb => hpair k hk a b ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2)
  have hm := (markedLabels_card P C hprime hinj).trans (Nat.mul_le_mul_right _ hC)
  refine ⟨C,hC,hm,?_,?_⟩
  · have ht : UniqueTargets v (fun a => a.2.val) := by
      refine unique_of_spacing (fun a : ↥A × ↥P => a.2.val) (fun a => a.1.val)
        m hr hgap (fun a => hp _ a.2.property) (fun a => hl _ a.2.property) ?_ ?_ hs
      · exact fun a b he hf => Prod.ext (Subtype.ext hf) (Subtype.ext he)
      · exact fun b c => hsep _ b.1.property _ c.1.property
    refine le_trans ?_ (Nat.mul_le_mul_left (2 * P.card) hm)
    exact markedRow_bound (primeEdges v τ)
      (fun e he => ((graph_spec (v := v) (lab := fun a => rationalBelow a.2.val)
        (τ := τ) (e := e)).mp he).1) (fun a => a.1.val) (fun a => a.2.val)
      (fun _ _ he hf => Prod.ext (Subtype.ext he) (Subtype.ext hf)) ht P
      (fun a => a.2.property) S x C
  · intro k hk a ha hP hu hb
    have hd := labelColours_avoid a C (fun q hq hc => hu q hq
      (Finset.mem_filter.mpr ⟨hP q hq,hc⟩))
    exact hit k hk a hd ⟨ha,hP,hb⟩

end SarnakK.Overlap
