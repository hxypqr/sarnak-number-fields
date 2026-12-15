module

public import SarnakK.ClusterColours

/-!
# Greedy packing and covering of large clusters

Choose a largest remaining cluster and discard all clusters meeting it
in at least k points. For the actual cover, assign each point only
once, using a largest eligible cluster through that point. The
envelopes used to check regularity can be much larger than this cover.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {α : Type}

/-- The selected clusters meet pairwise in fewer than k points, and
each candidate meets a selected cluster of at least its size. -/
structure Packing (F G : Finset (Finset α)) (k : ℕ) : Prop where
  subset : G ⊆ F
  sparse : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card < k
  hits : ∀ S ∈ F, ∃ T ∈ G, S.card ≤ T.card ∧ k ≤ (T ∩ S).card

theorem greedy_packing (F : Finset (Finset α)) (k : ℕ) (h : ∀ S ∈ F, k ≤ S.card) :
    ∃ G, Packing F G k := by
  suffices aux : ∀ n : ℕ, ∀ H : Finset (Finset α), H.card ≤ n →
      (∀ S ∈ H, k ≤ S.card) → ∃ G, Packing H G k from aux F.card F le_rfl h
  intro n
  induction n with
  | zero =>
    intro H hH _
    have he : H = ∅ := Finset.card_eq_zero.mp (by omega)
    subst H
    exact ⟨∅, fun _ h' => h', by simp, by simp⟩
  | succ n ih =>
    intro H hH hsize
    by_cases hh : H.Nonempty
    · obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image H Finset.card hh
      let J := H.filter fun S => (T ∩ S).card < k
      have hj : J ⊆ H := Finset.filter_subset _ _
      have hn : T ∉ J := by
        intro hm
        have ht := (Finset.mem_filter.mp hm).2
        rw [Finset.inter_self] at ht
        exact ht.not_ge (hsize _ hT)
      have hlt : J.card < H.card := Finset.card_lt_card ⟨hj, fun h' => hn (h' hT)⟩
      obtain ⟨G,hG⟩ := ih J (by omega) (fun S hS => hsize S (hj hS))
      have hb (S : Finset α) (hS : S ∈ G) : (T ∩ S).card < k :=
        (Finset.mem_filter.mp (hG.subset hS)).2
      refine ⟨insert T G, ?_, ?_, ?_⟩
      · intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact hT
        · exact hj (hG.subset hS)
      · intro A hA B hB hne
        rcases Finset.mem_insert.mp hA with rfl | hAG
        · rcases Finset.mem_insert.mp hB with rfl | hB
          · exact (hne rfl).elim
          · exact hb B hB
        · rcases Finset.mem_insert.mp hB with rfl | hB
          · rw [Finset.inter_comm]
            exact hb A hAG
          · exact hG.sparse A hAG B hB hne
      · intro S hS
        by_cases hst : k ≤ (T ∩ S).card
        · exact ⟨T,Finset.mem_insert_self _ _,hmax _ hS,hst⟩
        · obtain ⟨B,hB,hc,hb'⟩ := hG.hits S (Finset.mem_filter.mpr ⟨hS,not_le.mp hst⟩)
          exact ⟨B,Finset.mem_insert_of_mem hB,hc,hb'⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hh]
      exact ⟨∅,fun _ h' => h',by simp,by simp⟩

/-- Assigning each point to a single cluster contributes at most one
copy of the ambient set to the sum of the sizes. -/
theorem assignment_size (U : Finset α) (G : Finset (Finset α)) (f : α → Finset α) :
    (∑ T ∈ G, (U.filter fun x => f x = T).card) ≤ U.card := by
  have h (T : Finset α) : (U.filter fun x => f x = T).card =
      ∑ x ∈ U, if f x = T then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp only [h]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x ∈ U, 1 := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : f x ∈ G <;> simp [hx]
    _ = _ := by simp

/-- Ordered off-diagonal intersections. -/
def overlapCost (G : Finset (Finset α)) : ℕ :=
  ∑ T ∈ G, ∑ S ∈ G.erase T, (T ∩ S).card

theorem family_size (U : Finset α) (G : Finset (Finset α)) (hu : ∀ T ∈ G, T ⊆ U) :
    (∑ T ∈ G, T.card) ≤ U.card + overlapCost G := by
  have assign (x : α) : ∃ T : Finset α, (∃ S ∈ G, x ∈ S) → T ∈ G ∧ x ∈ T := by
    by_cases hx : ∃ S ∈ G, x ∈ S
    · obtain ⟨T,ht,hx⟩ := hx
      exact ⟨T,fun _ => ⟨ht,hx⟩⟩
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose f hf using assign
  refine le_trans ?_ (add_le_add (assignment_size U G f) le_rfl)
  rw [overlapCost, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T hT => ?_
  let H := (G.erase T).biUnion fun S => T ∩ S
  have hsub : T ⊆ (U.filter fun x => f x = T) ∪ H := by
    intro x hx
    by_cases he : f x = T
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hu T hT hx,he⟩))
    obtain ⟨hG,hf'⟩ := hf x ⟨T,hT,hx⟩
    exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨f x,Finset.mem_erase.mpr ⟨he,hG⟩,Finset.mem_inter.mpr ⟨hx,hf'⟩⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add le_rfl Finset.card_biUnion_le))

/-- Enlarge a selected cluster by every candidate meeting it in k points. -/
def envelope (F : Finset (Finset α)) (k : ℕ) (T : Finset α) : Finset α :=
  (F.filter fun S => k ≤ (T ∩ S).card).biUnion id

theorem cluster_cover (U : Finset α) (F : Finset (Finset α)) (k : ℕ)
    (hk : 0 < k) (hu : ∀ S ∈ F, S ⊆ U) (hsize : ∀ S ∈ F, k ≤ S.card) :
    ∃ G, Packing F G k ∧ ∃ C : Finset α → Finset α,
      (∀ T ∈ G, T ⊆ C T ∧ C T ⊆ envelope F k T) ∧
      (∀ S ∈ F, ∀ x ∈ S, ∃ T ∈ G, x ∈ C T ∧ S.card ≤ (C T).card) ∧
      (∑ T ∈ G, (C T).card) ≤ 2 * U.card + overlapCost G := by
  obtain ⟨G,hG⟩ := greedy_packing F k hsize
  have assign (x : α) : ∃ T : Finset α,
      (T ∈ G → x ∈ envelope F k T) ∧ (∀ S ∈ F, x ∈ S → T ∈ G ∧ S.card ≤ T.card) := by
    let H := F.filter fun S => x ∈ S
    by_cases hx : H.Nonempty
    · obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image H Finset.card hx
      obtain ⟨hs,hxs⟩ := Finset.mem_filter.mp hS
      obtain ⟨T,hT,hc,ht⟩ := hG.hits S hs
      exact ⟨T, fun _ => Finset.mem_biUnion.mpr ⟨S,Finset.mem_filter.mpr ⟨hs,ht⟩,hxs⟩,
        fun B hB hb => ⟨hT,(hmax B (Finset.mem_filter.mpr ⟨hB,hb⟩)).trans hc⟩⟩
    · refine ⟨∅,?_,fun S hS hs => (hx ⟨S,Finset.mem_filter.mpr ⟨hS,hs⟩⟩).elim⟩
      intro hT
      have hzero := hsize ∅ (hG.subset hT)
      rw [Finset.card_empty] at hzero
      exact (hk.not_ge hzero).elim
  choose f henv hdom using assign
  let C (T : Finset α) := T ∪ (U.filter fun x => f x = T)
  have hsub (T : Finset α) : T ⊆ C T :=
    fun _ h => Finset.mem_union.mpr (.inl h)
  refine ⟨G,hG,C,?_,?_,?_⟩
  · intro T hT
    refine ⟨hsub T,?_⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have ht : k ≤ (T ∩ T).card := by rw [Finset.inter_self]; exact hsize T (hG.subset hT)
      exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_filter.mpr ⟨hG.subset hT,ht⟩,hx⟩
    · have he := (Finset.mem_filter.mp hx).2
      rw [← he] at hT ⊢
      exact henv x hT
  · intro S hs x hx
    obtain ⟨ht,hc⟩ := hdom x S hs hx
    exact ⟨f x,ht,Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hu S hs hx,rfl⟩)),
      hc.trans (Finset.card_le_card (hsub _))⟩
  · have hsum := family_size U G (fun T ht => hu T (hG.subset ht))
    have hc : (∑ T ∈ G, (C T).card) ≤
        (∑ T ∈ G, T.card) + ∑ T ∈ G, (U.filter fun x => f x = T).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun T _ => Finset.card_union_le _ _
    have hm := assignment_size U G f
    omega

/-- A geometric radius increase driven by common neighbours. -/
def commonRule (k : ℕ) (R R' : α → α → Prop) : Prop :=
  ∀ x y, ∀ S : Finset α, k ≤ S.card → (∀ z ∈ S, R x z ∧ R y z) → R' x y

/-- Two radius increases give pairwise relatedness throughout each
envelope, including different candidates meeting its central cluster. -/
theorem envelope_related {F : Finset (Finset α)} {k : ℕ} {R R₁ R₂ : α → α → Prop}
    (hF : ∀ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, R x y)
    (h₁ : commonRule k R R₁) (h₂ : commonRule k R₁ R₂)
    {T : Finset α} (hT : T ∈ F) (hk : k ≤ T.card) :
    ∀ x ∈ envelope F k T, ∀ y ∈ envelope F k T, R₂ x y := by
  have h (x : α) (hx : x ∈ envelope F k T) (z : α) (hz : z ∈ T) : R₁ x z := by
    obtain ⟨S,hS,hxS⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hSF,ht⟩ := Finset.mem_filter.mp hS
    refine h₁ x z (T ∩ S) ht ?_
    intro a ha
    obtain ⟨haT,haS⟩ := Finset.mem_inter.mp ha
    exact ⟨hF S hSF x hxS a haS,hF T hT z hz a haT⟩
  exact fun x hx y hy => h₂ x y T hk (fun z hz => ⟨h x hx z hz,h y hy z hz⟩)

/-- Small nonempty intersections are the only possible source of ambiguity. -/
def thinOverlap (G : Finset (Finset α)) (E : Finset α → Finset α) (k : ℕ) : Finset α :=
  G.biUnion fun T => G.biUnion fun S =>
    if (E T ∩ E S).card < k then E T ∩ E S else ∅

theorem thinOverlap_iff {G : Finset (Finset α)} {E : Finset α → Finset α} {k : ℕ} {x : α} :
    x ∈ thinOverlap G E k ↔ ∃ T ∈ G, ∃ S ∈ G,
      (E T ∩ E S).card < k ∧ x ∈ E T ∧ x ∈ E S := by
  simp only [thinOverlap, Finset.mem_biUnion]
  constructor
  · rintro ⟨T,hT,S,hS,hx⟩
    split at hx
    · rename_i h
      exact ⟨T,hT,S,hS,h,Finset.mem_inter.mp hx⟩
    · simp at hx
  · rintro ⟨T,hT,S,hS,h,hx,hy⟩
    exact ⟨T,hT,S,hS,by rw [ite_eq_left h]; exact Finset.mem_inter.mpr ⟨hx,hy⟩⟩

theorem thinOverlap_card (G : Finset (Finset α)) (E : Finset α → Finset α) (k : ℕ) :
    (thinOverlap G E k).card ≤ G.card * (G.card * k) := by
  unfold thinOverlap
  refine Finset.card_biUnion_le_card_mul _ _ _ fun T _ => ?_
  refine Finset.card_biUnion_le_card_mul _ _ _ fun S _ => ?_
  split
  · exact le_of_lt (by assumption)
  · simp

/-- Count small intersections using local multiplicity rather than the
square of the global number of selected clusters. -/
theorem thinOverlap_windows {G : Finset (Finset α)} {E : Finset α → Finset α}
    (k : ℕ) (W : Finset (Finset α)) (near : Finset α → Finset (Finset α)) {M : ℕ}
    (hcover : ∀ T ∈ G, ∀ x ∈ E T, ∃ w ∈ W, x ∈ w)
    (hnear : ∀ w ∈ W, ∀ T ∈ G, ∀ x ∈ w, x ∈ E T → T ∈ near w)
    (hM : ∀ w ∈ W, (near w).card ≤ M) :
    (thinOverlap G E k).card ≤ W.card * (M * (M * k)) := by
  have hsub : thinOverlap G E k ⊆ W.biUnion fun w => thinOverlap (near w) E k := by
    intro x hx
    obtain ⟨T,hT,S,hS,h,hxT,hxS⟩ := thinOverlap_iff.mp hx
    obtain ⟨w,hw,hxw⟩ := hcover T hT x hxT
    exact Finset.mem_biUnion.mpr ⟨w,hw,thinOverlap_iff.mpr
      ⟨T,hnear w hw T hT x hxw hxT,S,hnear w hw S hS x hxw hxS,h,hxT,hxS⟩⟩
  refine le_trans (Finset.card_le_card hsub) (Finset.card_biUnion_le_card_mul _ _ _ ?_)
  intro w hw
  exact (thinOverlap_card (near w) E k).trans
    (Nat.mul_le_mul (hM w hw) (Nat.mul_le_mul_right k (hM w hw)))

/-- Outside the exceptional set all eligible clusters through a point
have a pairwise related union at the third enlarged radius. -/
theorem regular_through {F G : Finset (Finset α)} {k : ℕ} {R R₁ R₂ R₃ : α → α → Prop}
    (hp : Packing F G k) (hsize : ∀ S ∈ F, k ≤ S.card)
    (hF : ∀ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, R x y)
    (h₁ : commonRule k R R₁) (h₂ : commonRule k R₁ R₂) (h₃ : commonRule k R₂ R₃)
    {x : α} (hx : x ∉ thinOverlap G (envelope F k) k)
    {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hxA : x ∈ A) (hxB : x ∈ B) :
    ∀ a ∈ A, ∀ b ∈ B, R₃ a b := by
  obtain ⟨T,hT,_,ht⟩ := hp.hits A hA
  obtain ⟨S,hS,_,hs⟩ := hp.hits B hB
  have ha : A ⊆ envelope F k T :=
    fun _ h => Finset.mem_biUnion.mpr ⟨A,Finset.mem_filter.mpr ⟨hA,ht⟩,h⟩
  have hb : B ⊆ envelope F k S :=
    fun _ h => Finset.mem_biUnion.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,hs⟩,h⟩
  have hcard : k ≤ (envelope F k T ∩ envelope F k S).card :=
    le_of_not_gt fun h => hx (thinOverlap_iff.mpr ⟨T,hT,S,hS,h,ha hxA,hb hxB⟩)
  have hT' := envelope_related hF h₁ h₂ (hp.subset hT) (hsize T (hp.subset hT))
  have hS' := envelope_related hF h₁ h₂ (hp.subset hS) (hsize S (hp.subset hS))
  intro a hA' b hB'
  refine h₃ a b _ hcard ?_
  intro z hz
  obtain ⟨hzT,hzS⟩ := Finset.mem_inter.mp hz
  exact ⟨hT' a (ha hA') z hzT,hS' b (hb hB') z hzS⟩

/-- The actual union at a regular point inherits the enlarged relation
if the packing was chosen from all eligible clusters. -/
theorem regularUnion_related {V : Type} [Fintype α] {z : V → α}
    {Q : ℕ → α → α → Prop} {J : ℕ} {r : ℝ} {v : V}
    {F G : Finset (Finset α)} {k : ℕ} {R R₁ R₂ R₃ : α → α → Prop}
    (hp : Packing F G k) (hsize : ∀ S ∈ F, k ≤ S.card)
    (hF : ∀ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, R x y)
    (h₁ : commonRule k R R₁) (h₂ : commonRule k R₁ R₂) (h₃ : commonRule k R₂ R₃)
    (helig : ∀ i ≤ J, ∀ S, cluster z Q v i S → r ≤ (S.card : ℝ) → S ∈ F)
    (hx : z v ∉ thinOverlap G (envelope F k) k) :
    ∀ a ∈ regularUnion z Q J r v, ∀ b ∈ regularUnion z Q J r v, R₃ a b := by
  intro a ha b hb
  obtain ⟨i,hi,A,hA,hc,haA⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨j,hj,B,hB,hd,hbB⟩ := (Finset.mem_filter.mp hb).2
  exact regular_through hp hsize hF h₁ h₂ h₃ hx (helig i hi A hA hc) (helig j hj B hB hd)
    hA.1 hB.1 a haA b hbB

end SarnakK.RobustSet
