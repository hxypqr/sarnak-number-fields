module

public import SarnakK.SwapPairs
public import SarnakK.SwapAvoidance

/-!
# Finite exchanges outside a prescribed set of sites

Every row uses a pair of prime elements from the same window. All
labels, including those on different rows, have distinct principal
ideals. This permits joint CRT, and avoids repetitions from units.
Both reciprocal directions avoid the forbidden sites.
-/

@[expose] public section
noncomputable section
namespace SarnakK.SwapPairs
open Filter Topology OrdinaryLaw
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
    {T : ℕ → Finset (𝓞 K)} {I E : Finset K} {A R : ℝ}

structure Exchange (T : ℕ → Finset (𝓞 K)) (I E : Finset K) (A R : ℝ) where
  Row : Type
  [rows : Fintype Row]
  el : Row → Bool → 𝓞 K
  source : ∀ i, ∃ n, ∀ u, el i u ∈ T n
  prime : ∀ i u, Prime (Ideal.span {el i u})
  distinct : ∀ i j u v, Ideal.span {el i u} = Ideal.span {el j v} → i = j ∧ u = v
  large : ∀ i u, max (swapCutoff I E) (swapCutoff I I) < Ideal.absNorm (Ideal.span {el i u})
  ratio : ∀ i, 0 < norm (el i false) ∧ norm (el i false) ≤ norm (el i true) ∧
    norm (el i true) / norm (el i false) ≤ A
  mass : R ≤ ∑ i, 1 / norm (el i false)

theorem Exchange.avoids (D : Exchange T I E A R) (i : D.Row) (u : Bool)
    {x : K} (hx : x ∈ I) (hx0 : x ≠ 0) :
    (D.el i (!u) : K) / D.el i u * x ∉ E := by
  refine swap_avoids I E (D.prime i u) (D.prime i (!u)) ?_
    ((le_max_left _ _).trans_lt (D.large i u)) hx hx0
  intro h
  have he := (D.distinct _ _ _ _ h).2
  cases u <;> contradiction

theorem Exchange.separate (D : Exchange T I E A R) {i j : D.Row} (hij : i ≠ j)
    {x y : K} (hx : x ∈ I) (hx0 : x ≠ 0) (hy : y ∈ I) :
    (D.el i true : K) / D.el i false * x ≠ (D.el j true : K) / D.el j false * y := by
  refine swap_separate I I (D.prime i false) (D.prime i true)
    (D.prime j false) (D.prime j true) ?_ ?_
    ((le_max_right _ _).trans_lt (D.large i false)) hx hx0 hy
  · intro h
    have he := (D.distinct _ _ _ _ h).2
    contradiction
  · exact fun h => hij (D.distinct _ _ _ _ h).1

/-- Prime supply after fixing the cylinder and its forbidden sites.
Disjointness across scales and uniqueness within one scale are
separate geometric requirements on the chosen windows. -/
theorem exchange {P : ℕ → ℕ} {c C : ℝ}
    (h : MitsuiLower T P atTop) (hp : Tendsto P atTop atTop)
    (hc : 0 < c) (hC : 0 < C) (hA : 0 < A)
    (hlog : ∀ᶠ n in atTop, Real.log (P n : ℝ) ≤ A * ((n : ℝ) + 1))
    (hbox : ∀ᶠ n in atTop, ∀ x ∈ T n,
      c * (P n : ℝ) ^ Module.finrank ℚ K ≤ norm x ∧
      norm x ≤ C * (P n : ℝ) ^ Module.finrank ℚ K)
    (hprime : ∀ᶠ n in atTop, ∀ x ∈ T n, Prime (Ideal.span {x}))
    (hinj : ∀ᶠ n in atTop, Set.InjOn (fun x : 𝓞 K => Ideal.span ({x} : Set (𝓞 K))) ↑(T n))
    (hsep : ∀ᶠ n in atTop, ∀ m > n, ∀ x ∈ T n, ∀ y ∈ T m, Ideal.span {x} ≠ Ideal.span {y})
    (I E : Finset K) (R : ℝ) : Nonempty (Exchange T I E (C / c) R) := by
  let B := max (swapCutoff I E) (swapCutoff I I)
  have ht : Tendsto (fun n => (P n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hbig : ∀ᶠ n in atTop, ∀ x ∈ T n, B < Ideal.absNorm (Ideal.span {x}) := by
    filter_upwards [hbox, ht.eventually (eventually_ge_atTop 1),
      ht.eventually (eventually_gt_atTop ((B : ℝ) / c))] with n hn h1 h2
    intro x hx
    have hD : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hpow : (P n : ℝ) ≤ (P n : ℝ) ^ Module.finrank ℚ K := by
      simpa only [pow_one] using pow_le_pow_right₀ h1 hD
    have hu : (B : ℝ) < norm x := calc
      _ < (P n : ℝ) * c := (div_lt_iff₀ hc).mp h2
      _ = c * (P n : ℝ) := mul_comm _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpow hc.le).trans (hn x hx).1
    unfold norm at hu
    exact_mod_cast hu
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hprime.and (hinj.and (hsep.and hbig)))
  obtain ⟨a,b,ha,_,hmass,hratio⟩ := supply h hp hc hC hA hlog hbox L R
  let W := Finset.Ico a b
  let X := Σ n : ↥W, Fin (count (T n.val))
  let el : X → Bool → 𝓞 K := fun i u => pair (T i.1.val) i.2 u
  have hl (n : ↥W) : L ≤ n.val := ha.trans (Finset.mem_Ico.mp n.property).1
  have hmem (i : X) (u : Bool) : el i u ∈ T i.1.val := pair_mem _ _ _
  refine ⟨{ Row := X, el := el
            source := fun i => ⟨i.1.val,hmem i⟩
            prime := fun i u => (hL _ (hl i.1)).1 _ (hmem i u)
            distinct := ?_
            large := fun i u => (hL _ (hl i.1)).2.2.2 _ (hmem i u)
            ratio := fun i => hratio _ i.1.property i.2
            mass := ?_ }⟩
  · rintro ⟨n,i⟩ ⟨m,j⟩ u v he
    have hnm : n = m := by
      apply Subtype.ext
      rcases lt_trichotomy n.val m.val with hlt | heq | hgt
      · exact False.elim ((hL _ (hl n)).2.2.1 _ hlt _ (pair_mem _ i u) _ (pair_mem _ j v) he)
      · exact heq
      · exact False.elim ((hL _ (hl m)).2.2.1 _ hgt _ (pair_mem _ j v) _ (pair_mem _ i u) he.symm)
    subst m
    obtain ⟨hij,huv⟩ := pair_inj ((hL _ (hl n)).2.1 (pair_mem _ i u) (pair_mem _ j v) he)
    subst j
    exact ⟨rfl,huv⟩
  · change R ≤ ∑ i : (Σ n : ↥W, Fin (count (T n.val))), 1 / norm (p (T i.1.val) i.2)
    rw [Fintype.sum_sigma, Finset.sum_coe_sort W (fun n => ∑ i, 1 / norm (p (T n) i))]
    exact hmass

/-- Subsample a family at a geometric progression. Its ratio is chosen
once from the two norm constants, before specifying any forbidden sites.
The norm intervals then separate ideals on different scales. -/
theorem geometric {c C : ℝ} (h : MitsuiLower T id atTop) (hc : 0 < c) (hC : 0 < C)
    (hbox : ∀ᶠ P in atTop, ∀ x ∈ T P,
      c * (P : ℝ) ^ Module.finrank ℚ K ≤ norm x ∧
      norm x ≤ C * (P : ℝ) ^ Module.finrank ℚ K)
    (hprime : ∀ᶠ P in atTop, ∀ x ∈ T P, Prime (Ideal.span {x}))
    (hinj : ∀ᶠ P in atTop, Set.InjOn (fun x : 𝓞 K => Ideal.span ({x} : Set (𝓞 K))) ↑(T P)) :
    ∃ Q : ℕ, 1 < Q ∧ ∀ (I E : Finset K) (R : ℝ),
      Nonempty (Exchange (fun n => T (Q ^ n)) I E (C / c) R) := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (max 1 (C / c))
  have h1 : (1 : ℝ) < Q := (le_max_left _ _).trans_lt hQ
  have hQ0 := zero_lt_one.trans h1
  have hD : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hpow : (Q : ℝ) ≤ (Q : ℝ) ^ Module.finrank ℚ K := by
    simpa only [pow_one] using pow_le_pow_right₀ h1.le hD
  have hgap : C < c * (Q : ℝ) ^ Module.finrank ℚ K := by
    rw [mul_comm, ← div_lt_iff₀ hc]
    exact ((le_max_right _ _).trans_lt hQ).trans_le hpow
  have ht : Tendsto (fun n : ℕ => (Q : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h1
  have hp : Tendsto (fun n : ℕ => Q ^ n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b : ℝ))] with n hn
    exact_mod_cast hn
  have hcnt : MitsuiLower (fun n => T (Q ^ n)) (fun n => Q ^ n) atTop := by
    obtain ⟨d,hd,hm⟩ := h
    exact ⟨d,hd,hp.eventually hm⟩
  refine ⟨Q,by exact_mod_cast h1,?_⟩
  intro I E R
  refine exchange hcnt hp hc hC (Real.log_pos h1) ?_ (hp.eventually hbox)
    (hp.eventually hprime) (hp.eventually hinj) ?_ I E R
  · refine Eventually.of_forall fun n => ?_
    rw [Nat.cast_pow, Real.log_pow]
    linarith only [Real.log_pos h1]
  · obtain ⟨L,hL⟩ := eventually_atTop.1 (hp.eventually hbox)
    filter_upwards [eventually_ge_atTop L] with n hn
    intro m hnm x hx y hy he
    have hlt : C * ((Q ^ n : ℕ) : ℝ) ^ Module.finrank ℚ K <
        c * ((Q ^ m : ℕ) : ℝ) ^ Module.finrank ℚ K := by
      rw [Nat.cast_pow, Nat.cast_pow]
      calc
        _ < c * (Q : ℝ) ^ Module.finrank ℚ K * ((Q : ℝ) ^ n) ^ Module.finrank ℚ K :=
          mul_lt_mul_of_pos_right hgap (by positivity)
        _ = c * ((Q : ℝ) ^ (n + 1)) ^ Module.finrank ℚ K := by
          rw [pow_succ, mul_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ h1.le hnm) _) hc.le
    have hxy : norm x < norm y :=
      ((hL n hn x hx).2.trans_lt hlt).trans_le (hL m (hn.trans hnm.le) y hy).1
    unfold norm at hxy
    rw [he] at hxy
    exact (lt_irrefl _ hxy)

end SarnakK.SwapPairs
