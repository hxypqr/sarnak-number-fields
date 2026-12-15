module

public import SarnakK.MitsuiScale

/-!
# Prime pairs for exterior prediction

Split each enumerated prime window into disjoint pairs, discarding at
most one element. Order the two elements of a pair by ideal norm. The
reciprocal norms of the first elements have unbounded sum on every
tail, even though the ratio of the two norms stays bounded.

The counting argument does not infer separation of ideals from
separation of elements. Use windows disjoint in ideal space and
containing at most one generator per ideal for the CRT application.
-/

@[expose] public section
noncomputable section
namespace SarnakK.SwapPairs
open Filter Topology
open scoped NumberField Classical BigOperators

private theorem harmonic_tail (f : ℕ → ℝ) {d : ℝ} (hd : 0 < d)
    (a : ℕ) (ha : 0 < a) (hf : ∀ n ≥ a, d / ((n : ℝ) + 1) ≤ f n) (R : ℝ) :
    ∃ b ≥ a, R ≤ ∑ n ∈ Finset.Ico a b, f n := by
  have step (b : ℕ) (hb : a ≤ b) :
      d / 2 ≤ ∑ n ∈ Finset.Ico b (b+b), f n := by
    have hb' : 0 < b := ha.trans_le hb
    calc
      d / 2 = ∑ _n ∈ Finset.Ico b (b+b), d / ((b:ℝ) + b) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel]
        field_simp <;> ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
        refine le_trans ?_ (hf n (hb.trans hl))
        apply div_le_div_of_nonneg_left hd.le (by positivity)
        exact_mod_cast (show n + 1 ≤ b+b from hu)
  have blocks (m : ℕ) : ∃ b ≥ a, (m : ℝ) * (d / 2) ≤ ∑ n ∈ Finset.Ico a b, f n := by
    induction m with
    | zero => exact ⟨a,le_rfl,by simp⟩
    | succ m ih =>
      obtain ⟨b,hb,ht⟩ := ih
      refine ⟨b+b,by omega,?_⟩
      have he : Finset.Ico a (b+b) = Finset.Ico a b ∪ Finset.Ico b (b+b) := by
        ext n
        simp only [Finset.mem_Ico, Finset.mem_union]
        omega
      have hdis : Disjoint (Finset.Ico a b) (Finset.Ico b (b+b)) := by
        refine Finset.disjoint_left.mpr fun n hn hn' => ?_
        exact (Finset.mem_Ico.mp hn).2.not_ge (Finset.mem_Ico.mp hn').1
      rw [he, Finset.sum_union hdis, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ht (step b hb)
  obtain ⟨m,hm⟩ := exists_nat_gt (R / (d / 2))
  obtain ⟨b,hb,ht⟩ := blocks m
  exact ⟨b,hb,((div_lt_iff₀ (half_pos hd)).mp hm).le.trans ht⟩

/-- A lower bound for the number of pairs and an upper bound on the
first norm suffice to get large mass after any prescribed starting index. -/
theorem mass {M : ℕ → ℕ} (N : ∀ n, Fin (M n) → ℝ) (B : ℕ → ℝ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ n in atTop, 0 < B n ∧ c * B n / ((n : ℝ) + 1) ≤ M n ∧
      ∀ i, 0 < N n i ∧ N n i ≤ C * B n)
    (L : ℕ) (R : ℝ) :
    ∃ a b, L ≤ a ∧ a ≤ b ∧ R ≤ ∑ n ∈ Finset.Ico a b, ∑ i, 1 / N n i := by
  obtain ⟨a,ha⟩ := eventually_atTop.1
    (h.and ((eventually_ge_atTop L).and (eventually_gt_atTop (0 : ℕ))))
  refine ⟨a,?_⟩
  have lower (n : ℕ) (hn : a ≤ n) :
      c / C / ((n : ℝ) + 1) ≤ ∑ i, 1 / N n i := by
    obtain ⟨hB,hm,hN⟩ := (ha n hn).1
    calc
      _ = (c * B n / ((n : ℝ) + 1)) * (1 / (C * B n)) := by field_simp <;> ring
      _ ≤ (M n : ℝ) * (1 / (C * B n)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ = ∑ _i : Fin (M n), 1 / (C * B n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_left zero_le_one (hN i).1 (hN i).2
  obtain ⟨b,hb,hs⟩ := harmonic_tail _ (div_pos hc hC) a (ha a le_rfl).2.2 lower R
  exact ⟨b,(ha a le_rfl).2.1,hb,hs⟩

variable {K : Type} [Field K] [NumberField K]

def norm (x : 𝓞 K) : ℝ := Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K)))

def count (T : Finset (𝓞 K)) : ℕ := T.card / 2

private def idx (T : Finset (𝓞 K)) (i : Fin (count T)) (b : Bool) :
    Fin (Fintype.card ↥T) :=
  ⟨if b then count T + i.val else i.val, by
    rw [Fintype.card_coe]
    have hi := i.isLt
    unfold count at hi ⊢
    split <;> omega⟩

private def raw (T : Finset (𝓞 K)) (i : Fin (count T)) (b : Bool) : ↥T :=
  (Fintype.equivFin ↥T).symm (idx T i b)

private def swap (T : Finset (𝓞 K)) (i : Fin (count T)) : Bool :=
  decide (norm (raw T i true).val < norm (raw T i false).val)

def pair (T : Finset (𝓞 K)) (i : Fin (count T)) (b : Bool) : 𝓞 K :=
  (raw T i (if swap T i then !b else b)).val

def p (T : Finset (𝓞 K)) (i : Fin (count T)) := pair T i false
def q (T : Finset (𝓞 K)) (i : Fin (count T)) := pair T i true

theorem pair_mem (T : Finset (𝓞 K)) (i : Fin (count T)) (b : Bool) :
    pair T i b ∈ T :=
  (raw T i (if swap T i then !b else b)).property

theorem pair_inj {T : Finset (𝓞 K)} {i j : Fin (count T)} {b d : Bool}
    (h : pair T i b = pair T j d) : i = j ∧ b = d := by
  have aux (u v : Bool) (e : (raw T i u).val = (raw T j v).val) : i = j ∧ u = v := by
    have he' : idx T i u = idx T j v :=
      (Fintype.equivFin ↥T).symm.injective (show raw T i u = raw T j v from Subtype.ext e)
    have he := congrArg Fin.val he'
    have hi := i.isLt
    have hj := j.isLt
    cases u <;> cases v <;> simp [idx] at he
    all_goals first | exact ⟨he,rfl⟩ | exact ⟨Fin.ext he,rfl⟩ | omega
  obtain ⟨hij,hbd⟩ := aux (if swap T i then !b else b) (if swap T j then !d else d) h
  subst j
  refine ⟨rfl,?_⟩
  cases hs : swap T i <;> simpa [hs] using hbd

theorem ordered (T : Finset (𝓞 K)) (i : Fin (count T)) : norm (p T i) ≤ norm (q T i) := by
  by_cases h : norm (raw T i true).val < norm (raw T i false).val
  · simpa [p,q,pair,swap,h] using h.le
  · simpa [p,q,pair,swap,h] using le_of_not_gt h

/-- A fixed window at exponential scales. The logarithmic bound
applies, in particular, to dyadic scales. Only the lower count is
imported as an arithmetic input. -/
theorem supply {T : ℕ → Finset (𝓞 K)} {P : ℕ → ℕ} {c C A : ℝ}
    (h : MitsuiLower T P atTop) (hp : Tendsto P atTop atTop)
    (hc : 0 < c) (hC : 0 < C) (hA : 0 < A)
    (hlog : ∀ᶠ n in atTop, Real.log (P n : ℝ) ≤ A * ((n : ℝ) + 1))
    (hbox : ∀ᶠ n in atTop, ∀ x ∈ T n,
      c * (P n : ℝ) ^ Module.finrank ℚ K ≤ norm x ∧
      norm x ≤ C * (P n : ℝ) ^ Module.finrank ℚ K)
    (L : ℕ) (R : ℝ) :
    ∃ a b, L ≤ a ∧ a ≤ b ∧
      (R ≤ ∑ n ∈ Finset.Ico a b, ∑ i, 1 / norm (p (T n) i)) ∧
      ∀ n ∈ Finset.Ico a b, ∀ i, 0 < norm (p (T n) i) ∧
        norm (p (T n) i) ≤ norm (q (T n) i) ∧
        norm (q (T n) i) / norm (p (T n) i) ≤ C / c := by
  let B := fun n => (P n : ℝ) ^ Module.finrank ℚ K
  have hmany := (h.many hp).eventually (eventually_ge_atTop 2)
  obtain ⟨d,hd,hcnt⟩ := h
  have ht : Tendsto (fun n => (P n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hB : ∀ᶠ n in atTop, 0 < B n := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    exact pow_pos hn _
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hbox.and (hB.and (eventually_ge_atTop L)))
  obtain ⟨a,b,ha,hb,hs⟩ := mass (M := fun n => count (T n))
    (fun n i => norm (p (T n) i)) B (c := d / (3 * A)) (by positivity) hC (by
      filter_upwards [hbox,hB,hcnt,hmany,hlog,ht.eventually (eventually_gt_atTop 1)]
        with n hx hBn hcn hmn hln hpn
      refine ⟨hBn,?_,fun i => ⟨(mul_pos hc hBn).trans_le (hx _ (pair_mem _ i false)).1,
        (hx _ (pair_mem _ i false)).2⟩⟩
      rw [Fintype.card_coe] at hmn
      have hh : ((T n).card : ℝ) ≤ 3 * (count (T n) : ℝ) := by
        exact_mod_cast (show (T n).card ≤ 3 * count (T n) by unfold count; omega)
      apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3)
      calc
        _ = d * B n / (A * ((n : ℝ) + 1)) := by field_simp <;> ring
        _ ≤ d * B n / Real.log (P n : ℝ) :=
          div_le_div_of_nonneg_left (mul_pos hd hBn).le (Real.log_pos hpn) hln
        _ ≤ _ := hcn.trans hh) m R
  refine ⟨a,b,(hm a ha).2.2,hb,hs,?_⟩
  intro n hn i
  obtain ⟨hx,hBn,_⟩ := hm n (ha.trans (Finset.mem_Ico.mp hn).1)
  have hl : c * B n ≤ norm (p (T n) i) := (hx _ (pair_mem _ i false)).1
  have hu : norm (q (T n) i) ≤ C * B n := (hx _ (pair_mem _ i true)).2
  have hpos := (mul_pos hc hBn).trans_le hl
  refine ⟨hpos, ordered _ _, (div_le_div_iff₀ hpos hc).mpr ?_⟩
  calc
    _ ≤ C * B n * c := mul_le_mul_of_nonneg_right hu hc.le
    _ = C * (c * B n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hC.le

end SarnakK.SwapPairs
