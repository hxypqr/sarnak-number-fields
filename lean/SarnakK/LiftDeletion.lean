module

public import SarnakK.WalkExceptions
public import SarnakK.LiftRegion
public import SarnakK.PruningBudget

/-!
# The deletion and cluster-size budgets of one lift

Keep just the weak edges whose endpoints were reached. The removed
mass is bounded in terms of the original strong and weak edge losses.
For cluster transport we work with finite sets of labelled points.
The incidence and geometric hypotheses on one edge remain explicit.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V α : Type}

section Deletion
variable [Fintype V]

/-- Charge the weak-edge loss and then both endpoints of every missed
vertex. The weak kernel is supported on Z. -/
theorem reached_loss {m e : ℝ} (hm : 0 ≤ m) (T K : V → V → ℝ)
    (hs : ∀ x y, T x y = T y x) (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (hk : ∀ x y, 0 ≤ K x y) (hle : ∀ x y, K x y ≤ T x y)
    (hl : (m * ∑ x, m * ∑ y, (T x y - K x y)) ≤ e)
    (Z : Finset V) (hz : ∀ x y, 0 < K x y → x ∈ Z ∧ y ∈ Z) (P : V → Prop) :
    (m * ∑ x, m * ∑ y, (T x y - onSet K (Z.filter P) x y)) ≤
      e + 2 * mass m (missed Z P) := by
  refine pruned_edge_loss hm T (onSet K (Z.filter P)) (fun x y => T x y - K x y)
    hs h1 (onSet_nonneg K hk _) (fun x y => (onSet_le K hk _ x y).trans (hle x y))
    (fun x y => sub_nonneg.mpr (hle x y)) hl (missed Z P) ?_
  intro x hx y hy
  by_cases h : 0 < K x y
  · obtain ⟨hX,hY⟩ := hz x y h
    have ha : x ∈ Z.filter P := Finset.mem_filter.mpr
      ⟨hX, Classical.byContradiction fun h' => hx (Finset.mem_filter.mpr ⟨hX,h'⟩)⟩
    have hb : y ∈ Z.filter P := Finset.mem_filter.mpr
      ⟨hY, Classical.byContradiction fun h' => hy (Finset.mem_filter.mpr ⟨hY,h'⟩)⟩
    rw [onSet_eq K ha hb]
  · exact sub_le_sub_left ((not_lt.mp h).trans (onSet_nonneg K hk _ x y)) _

/-- External deletion budget for the next pruning round. The parameters
t₀ and t are the actual degree floors of the current region. -/
theorem lift_deletion {m L N β σ t₀ t e C ε : ℝ}
    (hL : 0 < L) (hN : 0 < N) (hm : m = 1 / L)
    (ht₀ : 0 < t₀) (ht : 0 < t) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hsmall : 2 * C * σ + ε ≤ t₀)
    (T K E : V → V → ℝ) (hs : ∀ x y, T x y = T y x)
    (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (hk : ∀ x y, 0 ≤ K x y) (hle : ∀ x y, K x y ≤ T x y)
    (hl : (m * ∑ x, m * ∑ y, (T x y - K x y)) ≤ e)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2))
    (c : V → V → ℕ) (hsub : ∀ x y, walkKernel L N c x y ≤ T x y)
    (hstrong : 4 * (m * ∑ x, m * ∑ y, (T x y - walkKernel L N c x y)) < β)
    (A U W : Finset V) (Z : ℕ → Finset V)
    (hr : LiftRegion m σ t₀ t β T U W Z) (hAU : A ⊆ U) (hA : σ ≤ mass m A)
    (hz : ∀ x y, 0 < K x y → x ∈ Z 4 ∧ y ∈ Z 4) :
    (m * ∑ x, m * ∑ y, (T x y -
      onSet K ((Z 4).filter ((spread K)^[6] (reached c A 4))) x y)) ≤
      e + 2 * weakLoss t e ((e + (2 * e + ε * σ) / t₀) / t₀ + (2 * e + ε * σ) / t₀) 4 := by
  have hP := lift_coverage hL hN hm ht₀ ht hc he hsmall T K E
    (fun x y => (hk x y).trans (hle x y)) hs h1 hle hl hdom hE c hsub hstrong A U W
    (fun B hB h => hr.paths A hAU B hB hA h) hr.left hr.right Z hr.start hr.back
  have hpos : 0 ≤ m := by rw [hm]; positivity
  exact (reached_loss hpos T K hs h1 hk hle hl (Z 4) hz _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hP (by norm_num)))

end Deletion

/-- Discard rows with more than a quarter bad entries. A distinguished
row survives, and any two retained rows have at least half the columns
as common neighbours, counted in the original set. -/
theorem retained_targets (S : Finset α) (R : α → α → Prop) (o : α) (ho : o ∈ S)
    (hrow : 4 * (S.filter fun z => ¬ R o z).card ≤ S.card)
    (hpairs : 8 * (∑ a ∈ S, (S.filter fun z => ¬ R a z).card) ≤ S.card ^ 2) :
    ∃ B ⊆ S, o ∈ B ∧ S.card ≤ 2 * B.card ∧
      ∀ a ∈ B, ∀ b ∈ B, S.card ≤ 2 * (S.filter fun z => R a z ∧ R b z).card := by
  let bad (a : α) := S.filter fun z => ¬ R a z
  let B := S.filter fun a => 4 * (bad a).card ≤ S.card
  let D := S.filter fun a => ¬ 4 * (bad a).card ≤ S.card
  have hd : D.card * S.card ≤ 4 * ∑ a ∈ S, (bad a).card := by
    calc
      _ = ∑ _a ∈ D, S.card := by simp
      _ ≤ ∑ a ∈ D, 4 * (bad a).card :=
        Finset.sum_le_sum fun a ha => (not_le.mp (Finset.mem_filter.mp ha).2).le
      _ ≤ ∑ a ∈ S, 4 * (bad a).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hd' : 2 * D.card ≤ S.card := by
    apply le_of_mul_le_mul_right _ (Finset.card_pos.mpr (show S.Nonempty from ⟨o,ho⟩))
    calc
      _ = 2 * (D.card * S.card) := Nat.mul_assoc _ _ _
      _ ≤ 2 * (4 * ∑ a ∈ S, (bad a).card) := Nat.mul_le_mul_left 2 hd
      _ = 8 * (∑ a ∈ S, (bad a).card) := by rw [← Nat.mul_assoc]
      _ ≤ S.card * S.card := by simpa only [sq, bad] using hpairs
  refine ⟨B, Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨ho,hrow⟩, ?_, ?_⟩
  · have hsum : S.card ≤ B.card + D.card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro a ha
      by_cases h : 4 * (bad a).card ≤ S.card
      · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨ha,h⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨ha,h⟩))
    omega
  · intro a ha b hb
    have hu : S ⊆ (S.filter fun z => R a z ∧ R b z) ∪ (bad a ∪ bad b) := by
      intro z hz
      by_cases h : R a z
      · by_cases h' : R b z
        · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hz,h,h'⟩))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
            (.inr (Finset.mem_filter.mpr ⟨hz,h'⟩))))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
          (.inl (Finset.mem_filter.mpr ⟨hz,h⟩))))
    have hsum := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have hab := Finset.card_union_le (bad a) (bad b)
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hb).2
    omega

/-- A cluster at a given radius index contains the designated point
and has all its pairs related at that radius. -/
def cluster (z : V → α) (R : ℕ → α → α → Prop) (x : V) (i : ℕ) (S : Finset α) : Prop :=
  z x ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, R i a b

/-- The correspondence retains distinct sources and targets. M can
record the full pair of labels of the particular edge being checked. -/
def linked (M : α → α → Prop) (A B : Finset α) : Prop :=
  ∃ F ⊆ A, ∃ f : α → α, Set.InjOn f ↑F ∧ B = F.image f ∧ ∀ a ∈ F, M a (f a)

/-- Pass from the two exceptional incidence counts to a transported
cluster. W is the set of members of the cover A having a matching edge.
The common-neighbour rule is used only on the retained pairs. -/
theorem cluster_transport {x y : V} {j : ℕ} {w : ℝ}
    (z : V → α) (R : ℕ → α → α → Prop) (M D : α → α → Prop)
    (A W : Finset α) (hW : W ⊆ A) (hx : z x ∈ W)
    (hw : w * A.card ≤ (W.card : ℝ))
    (f : α → α) (hf : Set.InjOn f ↑W) (hy : f (z x) = z y)
    (hM : ∀ a ∈ W, M a (f a))
    (hrow : 4 * (W.filter fun b => ¬ D (z x) b).card ≤ W.card)
    (hpairs : 8 * (∑ a ∈ W, (W.filter fun b => ¬ D a b).card) ≤ W.card ^ 2)
    (hcommon : ∀ a ∈ W, ∀ b ∈ W,
      W.card ≤ 2 * (W.filter fun c => D a c ∧ D b c).card → R j (f a) (f b)) :
    ∃ B, cluster z R y j B ∧ (w / 2) * A.card ≤ (B.card : ℝ) ∧ linked M A B := by
  obtain ⟨F, hF, hxF, hsize, hpair⟩ := retained_targets W D (z x) hx hrow hpairs
  have hinj : Set.InjOn f ↑F := hf.mono (show (↑F : Set α) ⊆ ↑W from fun _ h => hF h)
  refine ⟨F.image f, ⟨Finset.mem_image.mpr ⟨z x,hxF,hy⟩, ?_⟩, ?_, F, hF.trans hW,
    f, hinj, rfl, fun a ha => hM a (hF ha)⟩
  · intro a ha b hb
    obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
    exact hcommon _ (hF ha') _ (hF hb') (hpair a' ha' b' hb')
  · rw [Finset.card_image_of_injOn hinj]
    have hh : (W.card : ℝ) ≤ 2 * (F.card : ℝ) := by exact_mod_cast hsize
    linarith only [hw,hh]

/-- Avoid prescribed marked points at both ends of a correspondence. -/
theorem linked_avoid {M : α → α → Prop} {A B : Finset α} (h : linked M A B)
    (X Y : Finset α) (hn : X.card + Y.card < B.card) :
    ∃ a ∈ A, ∃ b ∈ B, a ∉ X ∧ b ∉ Y ∧ M a b := by
  obtain ⟨F,hF,f,hf,rfl,hM⟩ := h
  let G := F.filter fun a => f a ∈ Y
  have hG : G.card ≤ Y.card := by
    refine Finset.card_le_card_of_injOn f (fun a ha => (Finset.mem_filter.mp ha).2) ?_
    intro a ha b hb
    exact hf (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
  rw [Finset.card_image_of_injOn hf] at hn
  by_contra hno
  have hsub : F ⊆ X ∪ G := by
    intro a ha
    by_cases hx : a ∈ X
    · exact Finset.mem_union.mpr (.inl hx)
    by_cases hy : f a ∈ Y
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨ha,hy⟩))
    exact (hno ⟨a,hF ha,f a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hx,hy,hM a ha⟩).elim
  exact hn.not_ge ((Finset.card_le_card hsub).trans
    ((Finset.card_union_le X G).trans (add_le_add le_rfl hG)))

/-- Store a single arrival cluster and its actual step index. -/
def stored (C : V → ℕ → Finset α → Prop) (n : ℕ) (u : ℝ) (x : V) : Prop :=
  ∃ i ≤ n, ∃ S, C x i S ∧ u ≤ (S.card : ℝ)

/-- A local rule at each eligible radius. The final argument permits
one more transport at radius index 10. -/
def advances (C : V → ℕ → Finset α → Prop) (q a : ℝ) (x y : V) : Prop :=
  ∀ i ≤ 10, ∀ S, C x i S → q ≤ (S.card : ℝ) →
    ∃ B, C y (i + 1) B ∧ a * S.card ≤ (B.card : ℝ)

theorem stored_advance {C : V → ℕ → Finset α → Prop} {q a u : ℝ} {n : ℕ} {x y : V}
    (ha : 0 ≤ a) (hn : n ≤ 10) (hu : q ≤ u)
    (hs : stored C n u x) (hm : advances C q a x y) :
    stored C (n + 1) (u * a) y := by
  obtain ⟨i,hi,S,hS,hc⟩ := hs
  obtain ⟨B,hB,hb⟩ := hm i (hi.trans hn) S hS (hu.trans hc)
  refine ⟨i + 1,Nat.succ_le_succ hi,B,hB,?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hc ha).trans hb

theorem strong_storage {C : V → ℕ → Finset α → Prop} {q a u : ℝ}
    (hu : 0 ≤ u) (ha : 0 ≤ a) (ha' : a ≤ 1) (hq : q ≤ u * a ^ 4)
    (c : V → V → ℕ) (hm : ∀ x y, 0 < c x y → advances C q a x y)
    (A : Finset V) (hA : ∀ x ∈ A, stored C 0 u x) :
    ∀ x, reached c A 4 x → stored C 4 (u * a ^ 4) x := by
  rintro x ⟨p,hp,rfl,hs⟩
  have h (i : ℕ) (hi : i ≤ 4) : stored C i (u * a ^ i) (p i) := by
    induction i with
    | zero => simpa only [pow_zero, mul_one] using hA _ hp
    | succ i ih =>
      rw [pow_succ, ← mul_assoc]
      refine stored_advance ha (by omega) ?_ (ih (by omega)) (hm _ _ (hs i hi))
      exact hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha' (by omega)) hu)
  exact h 4 le_rfl

theorem weak_storage {C : V → ℕ → Finset α → Prop} {q a u : ℝ}
    (hu : 0 ≤ u) (ha : 0 ≤ a) (ha' : a ≤ 1) (hq : q ≤ u * a ^ 6)
    (K : V → V → ℝ) (hm : ∀ x y, 0 < K x y → advances C q a y x)
    (P : V → Prop) (hP : ∀ x, P x → stored C 4 u x) :
    ∀ x, ((spread K)^[6] P) x → stored C 10 (u * a ^ 6) x := by
  have h (i : ℕ) (hi : i ≤ 6) : ∀ x, ((spread K)^[i] P) x →
      stored C (4 + i) (u * a ^ i) x := by
    induction i with
    | zero =>
      intro x hx
      simpa only [pow_zero, mul_one] using hP x hx
    | succ i ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      rw [pow_succ, ← mul_assoc]
      rcases hx with hx | ⟨y,hy,hxy⟩
      · obtain ⟨j,hj,S,hS,hs⟩ := ih (by omega) x hx
        exact ⟨j,by omega,S,hS,(mul_le_of_le_one_right (by positivity) ha').trans hs⟩
      · refine stored_advance (n := 4 + i) ha (by omega) ?_ (ih (by omega) y hy) (hm _ _ hxy)
        exact hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha' (by omega)) hu)
  exact h 6 le_rfl

/-- One covering cluster A through the source and its successful subset W.
The parameter a is half the required successful proportion. Geometric
input consists of the two bad-incidence counts and the common-neighbour
rule at the next radius. -/
def transportReady (z : V → α) (R : ℕ → α → α → Prop) (q a : ℝ)
    (x y : V) (M : α → α → Prop) : Prop :=
  ∀ i ≤ 10, ∀ S, cluster z R x i S → q ≤ (S.card : ℝ) →
    ∃ (A W : Finset α) (D : α → α → Prop) (f : α → α),
      cluster z R x (i + 1) A ∧ S.card ≤ A.card ∧ W ⊆ A ∧ z x ∈ W ∧
      (2 * a) * A.card ≤ (W.card : ℝ) ∧ Set.InjOn f ↑W ∧ f (z x) = z y ∧
      (∀ b ∈ W, M b (f b)) ∧
      4 * (W.filter fun b => ¬ D (z x) b).card ≤ W.card ∧
      8 * (∑ b ∈ W, (W.filter fun d => ¬ D b d).card) ≤ W.card ^ 2 ∧
      ∀ b ∈ W, ∀ d ∈ W, W.card ≤ 2 * (W.filter fun v => D b v ∧ D d v).card →
        R (i + 1) (f b) (f d)

theorem transported_pair {z : V → α} {R : ℕ → α → α → Prop} {q a : ℝ}
    {x y : V} {M : α → α → Prop} (hr : transportReady z R q a x y M)
    {i : ℕ} (hi : i ≤ 10) {S : Finset α} (hs : cluster z R x i S) (hq : q ≤ (S.card : ℝ)) :
    ∃ A B, cluster z R x (i + 1) A ∧ cluster z R y (i + 1) B ∧
      S.card ≤ A.card ∧ a * A.card ≤ (B.card : ℝ) ∧ linked M A B := by
  obtain ⟨A,W,D,f,hA,hc,hw,hx,hsize,hf,hy,hM,hrow,hpairs,hcommon⟩ := hr i hi S hs hq
  obtain ⟨B,hB,hb,hl⟩ := cluster_transport z R M D A W hw hx hsize f hf hy hM hrow hpairs hcommon
  exact ⟨A,B,hA,hB,hc,by linarith only [hb],hl⟩

theorem ready_advance {z : V → α} {R : ℕ → α → α → Prop} {q a : ℝ}
    {x y : V} {M : α → α → Prop} (ha : 0 ≤ a) (hr : transportReady z R q a x y M) :
    advances (cluster z R) q a x y := by
  intro i hi S hs hq
  obtain ⟨A,B,_,hB,hc,hb,_⟩ := transported_pair hr hi hs hq
  exact ⟨B,hB,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) ha).trans hb⟩

/-- Store a cluster after at most ten steps. The seventh weak factor is
reserved for the final edge check. -/
theorem lift_storage {z : V → α} {R : ℕ → α → α → Prop} {q a b u : ℝ}
    (hu : 0 ≤ u) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hq : q ≤ u * a ^ 4 * b ^ 7)
    (c : V → V → ℕ) (hs : ∀ x y, 0 < c x y → ∃ M, transportReady z R q a x y M)
    (K : V → V → ℝ) (hw : ∀ x y, 0 < K x y → ∃ M, transportReady z R q b y x M)
    (A : Finset V) (hA : ∀ x ∈ A, stored (cluster z R) 0 u x) :
    ∀ x, ((spread K)^[6] (reached c A 4)) x →
      stored (cluster z R) 10 (u * a ^ 4 * b ^ 6) x := by
  have hs' (x y : V) (h : 0 < c x y) : advances (cluster z R) q a x y := by
    obtain ⟨M,hM⟩ := hs x y h
    exact ready_advance ha hM
  have hw' (x y : V) (h : 0 < K x y) : advances (cluster z R) q b y x := by
    obtain ⟨M,hM⟩ := hw x y h
    exact ready_advance hb hM
  have h4 : q ≤ u * a ^ 4 :=
    hq.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hb hb'))
  have h6 : q ≤ u * a ^ 4 * b ^ 6 :=
    hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb hb' (by norm_num)) (by positivity))
  exact weak_storage (by positivity) hb hb' h6 K hw' (reached c A 4)
    (strong_storage hu ha ha' h4 c hs' A hA)

/-- The last check uses the stored cluster once. Both enlarged clusters
are large enough and there is a corresponding unmarked pair. -/
theorem check_transport {z : V → α} {R : ℕ → α → α → Prop} {q b u : ℝ}
    {x y : V} {M : α → α → Prop} (hu : 0 ≤ u) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hq : q ≤ u * b) (hs : stored (cluster z R) 10 u x)
    (hr : transportReady z R q b x y M) (X Y : Finset α)
    (hn : ((X.card + Y.card : ℕ) : ℝ) < q) :
    ∃ j ≤ 11, ∃ A B, cluster z R x j A ∧ cluster z R y j B ∧
      q ≤ (A.card : ℝ) ∧ q ≤ (B.card : ℝ) ∧
      ∃ a ∈ A, ∃ d ∈ B, a ∉ X ∧ d ∉ Y ∧ M a d := by
  obtain ⟨i,hi,S,hS,hc⟩ := hs
  have hl := hq.trans (mul_le_of_le_one_right hu hb')
  obtain ⟨A,B,hA,hB,hsize,hbB,hlink⟩ := transported_pair hr hi hS (hl.trans hc)
  have hA' := hc.trans (Nat.cast_le.mpr hsize)
  have hB' : q ≤ (B.card : ℝ) := by
    rw [mul_comm] at hq
    exact hq.trans ((mul_le_mul_of_nonneg_left hA' hb).trans hbB)
  exact ⟨i + 1,by omega,A,B,hA,hB,hl.trans hA',hB',
    linked_avoid hlink X Y (Nat.cast_lt.mp (hn.trans_le hB'))⟩

end SarnakK.RobustSet
