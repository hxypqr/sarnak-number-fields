module

public import SarnakK.PruningBudget

/-!
# Pruning with several designated target sets

An individual vertex may be subject to several requirements, for instance
degree into the opposite side of a bipartite graph and degree into an
earlier expansion layer. Delete one failing vertex at a time. A failed
requirement certifies a loss to external deletions or earlier removals.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type}

def peelNext (A : Finset V) (bad : Finset V → V → Prop) (R : Finset V) : Finset V :=
  if h : ∃ x ∈ A \ R, bad R x then insert h.choose R else R

theorem peelNext_spec (A : Finset V) (bad : Finset V → V → Prop) (R : Finset V) :
    R ⊆ peelNext A bad R ∧
    (peelNext A bad R).card ≤ R.card + 1 ∧
    (∀ x ∈ peelNext A bad R, x ∉ R → x ∈ A ∧ bad R x) ∧
    ((∃ x ∈ A \ R, bad R x) → R.card < (peelNext A bad R).card) := by
  unfold peelNext
  split
  · rename_i h
    obtain ⟨hx,hb⟩ := h.choose_spec
    obtain ⟨hxA,hxR⟩ := Finset.mem_sdiff.mp hx
    rw [Finset.card_insert_of_notMem hxR]
    refine ⟨fun _ hy => Finset.mem_insert.mpr (Or.inr hy), le_rfl, ?_,
      fun _ => Nat.lt_succ_self _⟩
    intro y hy hn
    rw [(Finset.mem_insert.mp hy).resolve_right hn]
    exact ⟨hxA,hb⟩
  · rename_i hn
    exact ⟨fun _ hx => hx, Nat.le_succ _, fun _ hx h => False.elim (h hx),
      fun h => False.elim (hn h)⟩

/-- There is a terminal stage even if the failure predicate depends
arbitrarily on the previously removed vertices. -/
theorem peeling_orbit (A : Finset V) (bad : Finset V → V → Prop) :
    ∃ R : ℕ → Finset V, ∃ n : ℕ,
      (∀ k, R k ⊆ A) ∧ R 0 = ∅ ∧ (∀ k, R k ⊆ R (k + 1)) ∧
      (∀ k, (R (k + 1)).card ≤ (R k).card + 1) ∧
      (∀ k, ∀ x ∈ R (k + 1), x ∉ R k → bad (R k) x) ∧
      ¬ ∃ x ∈ A \ R n, bad (R n) x := by
  let R := fun k : ℕ => (peelNext A bad)^[k] ∅
  have hzero : R 0 = ∅ := rfl
  have hspec (k : ℕ) :
      R k ⊆ R (k + 1) ∧ (R (k + 1)).card ≤ (R k).card + 1 ∧
      (∀ x ∈ R (k + 1), x ∉ R k → x ∈ A ∧ bad (R k) x) ∧
      ((∃ x ∈ A \ R k, bad (R k) x) → (R k).card < (R (k + 1)).card) := by
    rw [show R (k + 1) = peelNext A bad (R k) by simp only [R, Function.iterate_succ_apply']]
    exact peelNext_spec A bad (R k)
  have hbound (k : ℕ) : R k ⊆ A := by
    induction k with
    | zero => rw [hzero]; exact Finset.empty_subset _
    | succ k ih =>
      intro x hx
      by_cases hn : x ∈ R k
      · exact ih hn
      exact ((hspec k).2.2.1 x hx hn).1
  have hstop : ∃ n : ℕ, ¬ ∃ x ∈ A \ R n, bad (R n) x := by
    by_contra hn
    have hsome (k : ℕ) : ∃ x ∈ A \ R k, bad (R k) x := by
      by_contra h
      exact hn ⟨k,h⟩
    have hmin (k : ℕ) : k ≤ (R k).card := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih ((hspec k).2.2.2 (hsome k)))
    exact (Nat.lt_irrefl A.card)
      ((hmin (A.card + 1)).trans (Finset.card_le_card (hbound (A.card + 1))))
  obtain ⟨n,hn⟩ := hstop
  exact ⟨R,n,hbound,hzero,fun k => (hspec k).1,fun k => (hspec k).2.1,
    fun k x hx h => ((hspec k).2.2.1 x hx h).2,hn⟩

section Budget

variable [Fintype V]

/-- The paid loss in a single failed degree requirement. -/
theorem failed_degree_charge {m t : ℝ} (hm : 0 ≤ m)
    (T T' : V → V → ℝ) (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (R S : Finset V) (x : V) (hreq : t ≤ m * ∑ y ∈ S, T x y)
    (hbad : (m * ∑ y ∈ S \ R, T' x y) < t / 2) :
    t / 2 ≤ (m * ∑ y, (T x y - T' x y)) + (m * ∑ y ∈ R, T x y) := by
  have hsd : S \ (S ∩ R) = S \ R := by
    ext y
    by_cases hy : y ∈ S <;> simp [hy]
  have hsplit := Finset.sum_sdiff (show S ∩ R ⊆ S from Finset.inter_subset_left) (f := T' x)
  rw [hsd] at hsplit
  have hprev : (m * ∑ y ∈ S ∩ R, T' x y) ≤ m * ∑ y ∈ R, T x y := by
    refine mul_le_mul_of_nonneg_left ?_ hm
    calc
      _ ≤ ∑ y ∈ R, T' x y := Finset.sum_le_sum_of_subset_of_nonneg
        Finset.inter_subset_right (fun y _ _ => hp x y)
      _ ≤ _ := Finset.sum_le_sum fun y _ => hle x y
  have hd : (m * ∑ y ∈ S, (T x y - T' x y)) ≤ m * ∑ y, (T x y - T' x y) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun y _ _ => sub_nonneg.mpr (hle x y))) hm
  rw [Finset.sum_sub_distrib, mul_sub, ← hsplit, mul_add] at hd
  linarith only [hreq, hbad, hprev, hd]

theorem peeling_process {m t : ℝ} (hm : 0 ≤ m)
    (T T' : V → V → ℝ) (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (A : Finset V) (goals : V → Finset (Finset V))
    (hreq : ∀ x ∈ A, ∀ S ∈ goals x, t ≤ m * ∑ y ∈ S, T x y) :
    ∃ R : ℕ → Finset V, ∃ n : ℕ,
      R n ⊆ A ∧ R 0 = ∅ ∧ (∀ k, R k ⊆ R (k + 1)) ∧
      (∀ k, (R (k + 1)).card ≤ (R k).card + 1) ∧
      (∀ k, ∀ x ∈ R (k + 1), x ∉ R k →
        t / 2 ≤ (m * ∑ y, (T x y - T' x y)) + (m * ∑ y ∈ R k, T x y)) ∧
      (∀ x ∈ A \ R n, ∀ S ∈ goals x, t / 2 ≤ m * ∑ y ∈ S \ R n, T' x y) := by
  let bad (R : Finset V) (x : V) := ∃ S ∈ goals x, (m * ∑ y ∈ S \ R, T' x y) < t / 2
  obtain ⟨R,n,hsub,h0,hinc,hone,hfail,hstop⟩ := peeling_orbit A bad
  refine ⟨R,n,hsub n,h0,hinc,hone,?_,?_⟩
  · intro k x hx hn
    obtain ⟨S,hS,hbad⟩ := hfail k x hx hn
    exact failed_degree_charge hm T T' hp hle (R k) S x (hreq x (hsub (k + 1) hx) S hS) hbad
  · intro x hx S hS
    exact le_of_not_gt fun h => hstop ⟨x,hx,S,hS,h⟩

/-- Simultaneous minimum degrees after a small external loss. The same
deleted set works for every requirement at every surviving vertex. -/
theorem peeled_survivors {m t C ε e b : ℝ} (hm : 0 ≤ m) (ht : 0 < t)
    (hc : 0 ≤ C) (he : 0 ≤ e) (hε : 8 * C * ε ≤ t) (hb : 8 * C * b ≤ t)
    (hgap : 4 * e + t * m ≤ t * b)
    (T T' E : V → V → ℝ) (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (hext : (m * ∑ x, m * ∑ y, (T x y - T' x y)) ≤ e)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ C * ε * (m * ∑ x, f x ^ 2))
    (A : Finset V) (goals : V → Finset (Finset V))
    (hreq : ∀ x ∈ A, ∀ S ∈ goals x, t ≤ m * ∑ y ∈ S, T x y) :
    ∃ R ⊆ A, t * mass m R ≤ 4 * e ∧
      (∀ x ∈ A \ R, ∀ S ∈ goals x, t / 2 ≤ m * ∑ y ∈ S \ R, T' x y) := by
  obtain ⟨R,n,hsub,h0,hinc,hone,hnew,hend⟩ := peeling_process hm T T' hp hle A goals hreq
  refine ⟨R n,hsub,?_,hend⟩
  exact pruned_mass hm ht hc he hε hb hgap T (fun x y => T x y - T' x y) E
    (fun x y => (hp x y).trans (hle x y)) (fun x y => sub_nonneg.mpr (hle x y))
    hext hdom hE R h0 hinc hone hnew n

/-- Keep half the original degree into *each* target above the common
cutoff. This protects stronger requirements such as the two initial
bipartite degrees even when later layers use a much smaller threshold. -/
theorem peeled_half_rows {m t C ε e b : ℝ} (hm : 0 ≤ m) (ht : 0 < t)
    (hc : 0 ≤ C) (he : 0 ≤ e) (hε : 8 * C * ε ≤ t) (hb : 8 * C * b ≤ t)
    (hgap : 4 * e + t * m ≤ t * b)
    (T T' E : V → V → ℝ) (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (hext : (m * ∑ x, m * ∑ y, (T x y - T' x y)) ≤ e)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ C * ε * (m * ∑ x, f x ^ 2))
    (A : Finset V) :
    ∃ R ⊆ A, t * mass m R ≤ 4 * e ∧
      (∀ x ∈ A \ R, ∀ S : Finset V, (t ≤ m * ∑ y ∈ S, T x y) →
        (m * ∑ y ∈ S, T x y) / 2 ≤ m * ∑ y ∈ S \ R, T' x y) := by
  let bad (R : Finset V) (x : V) := ∃ S : Finset V,
    t ≤ (m * ∑ y ∈ S, T x y) ∧ (m * ∑ y ∈ S \ R, T' x y) < (m * ∑ y ∈ S, T x y) / 2
  obtain ⟨R,n,hsub,h0,hinc,hone,hfail,hstop⟩ := peeling_orbit A bad
  refine ⟨R n,hsub n,?_,?_⟩
  · refine pruned_mass hm ht hc he hε hb hgap T (fun x y => T x y - T' x y) E
      (fun x y => (hp x y).trans (hle x y)) (fun x y => sub_nonneg.mpr (hle x y))
      hext hdom hE R h0 hinc hone ?_ n
    intro k x hx hn
    obtain ⟨S,hS,hbad⟩ := hfail k x hx hn
    have h := failed_degree_charge hm T T' hp hle (R k) S x le_rfl hbad
    linarith only [hS,h]
  · intro x hx S hS
    exact le_of_not_gt fun h => hstop ⟨x,hx,S,hS,h⟩

end Budget

def halfRows (m t : ℝ) (T T' : V → V → ℝ) (A R : Finset V) : Prop :=
  ∀ x ∈ A \ R, ∀ S : Finset V, (t ≤ m * ∑ y ∈ S, T x y) →
    (m * ∑ y ∈ S, T x y) / 2 ≤ m * ∑ y ∈ S \ R, T' x y

/-- Intersect all admissible deletion sets so that the surviving set
is independent of the order of pruning. -/
def forced (m t : ℝ) (T T' : V → V → ℝ) (A : Finset V) : Finset V :=
  A.filter fun x => ∀ R ⊆ A, halfRows m t T T' A R → x ∈ R

theorem forced_subset (m t : ℝ) (T T' : V → V → ℝ) (A : Finset V) :
    forced m t T T' A ⊆ A :=
  Finset.filter_subset _ _

theorem forced_minimal (m t : ℝ) (T T' : V → V → ℝ) (A R : Finset V)
    (hR : R ⊆ A) (hv : halfRows m t T T' A R) : forced m t T T' A ⊆ R := by
  intro x hx
  exact (Finset.mem_filter.mp hx).2 R hR hv

/-- Every vertex outside the intersection survives at least one admissible
deletion. The intersection only enlarges its available target sets. -/
theorem forced_half_rows {m : ℝ} (hm : 0 ≤ m) (t : ℝ)
    (T T' : V → V → ℝ) (hp : ∀ x y, 0 ≤ T' x y) (A : Finset V) :
    halfRows m t T T' A (forced m t T T' A) := by
  intro x hx S hS
  obtain ⟨hxA,hxR⟩ := Finset.mem_sdiff.mp hx
  by_contra h
  apply hxR
  refine Finset.mem_filter.mpr ⟨hxA,?_⟩
  intro R hR hv
  by_contra hn
  apply h
  refine (hv x (Finset.mem_sdiff.mpr ⟨hxA,hn⟩) S hS).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun y _ _ => hp x y)) hm
  intro y hy
  obtain ⟨hyS,hyR⟩ := Finset.mem_sdiff.mp hy
  exact Finset.mem_sdiff.mpr ⟨hyS,fun h' => hyR (forced_minimal m t T T' A R hR hv h')⟩

theorem forced_antitone {m : ℝ} (hm : 0 ≤ m) (t : ℝ)
    (T T₁ T₂ : V → V → ℝ) (hp : ∀ x y, 0 ≤ T₂ x y)
    (hle : ∀ x y, T₂ x y ≤ T₁ x y) (A : Finset V) :
    forced m t T T₁ A ⊆ forced m t T T₂ A := by
  refine forced_minimal m t T T₁ A _ (forced_subset m t T T₂ A) ?_
  intro x hx S hS
  exact (forced_half_rows hm t T T₂ hp A x hx S hS).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hle x y) hm)

variable [Fintype V]

theorem forced_budget {m t C ε e b : ℝ} (hm : 0 ≤ m) (ht : 0 < t)
    (hc : 0 ≤ C) (he : 0 ≤ e) (hε : 8 * C * ε ≤ t) (hb : 8 * C * b ≤ t)
    (hgap : 4 * e + t * m ≤ t * b)
    (T T' E : V → V → ℝ) (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (hext : (m * ∑ x, m * ∑ y, (T x y - T' x y)) ≤ e)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ C * ε * (m * ∑ x, f x ^ 2))
    (A : Finset V) : t * mass m (forced m t T T' A) ≤ 4 * e := by
  obtain ⟨R,hR,hbound,hv⟩ :=
    peeled_half_rows hm ht hc he hε hb hgap T T' E hp hle hext hdom hE A
  have hsub := forced_minimal m t T T' A R hR hv
  have hmass : mass m (forced m t T T' A) ≤ mass m R :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) hm
  exact (mul_le_mul_of_nonneg_left hmass ht.le).trans hbound

/-- The same cumulative budget works throughout a decreasing sequence of
external kernels. At each round we retain the largest permissible set
of vertices. All degrees are compared with the initial kernel. -/
theorem peeling_rounds {m t C ε e b : ℝ} (hm : 0 ≤ m) (ht : 0 < t)
    (hc : 0 ≤ C) (he : 0 ≤ e) (hε : 8 * C * ε ≤ t) (hb : 8 * C * b ≤ t)
    (hgap : 4 * e + t * m ≤ t * b)
    (T E : V → V → ℝ) (T' : ℕ → V → V → ℝ)
    (hp : ∀ k x y, 0 ≤ T' k x y) (hle : ∀ k x y, T' k x y ≤ T x y)
    (hdec : ∀ j k : ℕ, j ≤ k → ∀ x y, T' k x y ≤ T' j x y)
    (hext : ∀ k, (m * ∑ x, m * ∑ y, (T x y - T' k x y)) ≤ e)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ C * ε * (m * ∑ x, f x ^ 2))
    (A : Finset V) :
    ∃ R : ℕ → Finset V, (∀ k, R k ⊆ A) ∧ (∀ j k, j ≤ k → R j ⊆ R k) ∧
      (∀ k, t * mass m (R k) ≤ 4 * e) ∧ (∀ k, halfRows m t T (T' k) A (R k)) ∧
      (∀ k, ∀ Z ⊆ A, halfRows m t T (T' k) A Z → R k ⊆ Z) := by
  refine ⟨fun k => forced m t T (T' k) A,fun k => forced_subset m t T (T' k) A,?_,?_,?_,?_⟩
  · exact fun j k hjk => forced_antitone hm t T (T' j) (T' k) (hp k) (hdec j k hjk) A
  · exact fun k => forced_budget hm ht hc he hε hb hgap T (T' k) E
      (hp k) (hle k) (hext k) hdom hE A
  · exact fun k => forced_half_rows hm t T (T' k) (hp k) A
  · exact fun k Z => forced_minimal m t T (T' k) A Z

end SarnakK.RobustSet
