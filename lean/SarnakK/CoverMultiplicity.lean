module

public import SarnakK.ClusterCover

/-!
# Multiplicity of a packed family in a window

The Cauchy–Schwarz estimate is applied to the incidence multiplicity on
the local set of available points. The same local bound controls the
sum of pairwise overlaps and the exceptional set for regularity.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {α : Type}

/-- Expand the second moment into ordered pairs, including the diagonal. -/
theorem incidence_cs (U : Finset α) (G : Finset (Finset α))
    (hu : ∀ A ∈ G, A ⊆ U) :
    (∑ A ∈ G, A.card) ^ 2 ≤ U.card * ∑ A ∈ G, ∑ B ∈ G, (A ∩ B).card := by
  let f (A : Finset α) (x : α) : ℝ := if x ∈ A then 1 else 0
  let d (x : α) := ∑ A ∈ G, f A x
  have h (A : Finset α) (ha : A ⊆ U) : (∑ x ∈ U, f A x) = (A.card : ℝ) := by
    have he : U.filter (fun x => x ∈ A) = A := by
      ext x
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨ha h,h⟩⟩
    unfold f
    rw [← Finset.sum_filter, he]
    simp
  have hsum : (∑ x ∈ U, d x) = ∑ A ∈ G, (A.card : ℝ) := by
    unfold d
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A ha => h A (hu A ha)
  have hsq (x : α) : d x ^ 2 = ∑ A ∈ G, ∑ B ∈ G, f (A ∩ B) x := by
    have he (A B : Finset α) : f A x * f B x = f (A ∩ B) x := by
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [f,ha,hb]
    unfold d
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum, he]
  have hsum₂ : (∑ x ∈ U, d x ^ 2) =
      ∑ A ∈ G, ∑ B ∈ G, ((A ∩ B).card : ℝ) := by
    simp only [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A ha => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun B _ =>
      h (A ∩ B) (fun _ hx => hu A ha (Finset.mem_inter.mp hx).1)
  have hcs : (∑ x ∈ U, d x) ^ 2 ≤ (U.card : ℝ) * ∑ x ∈ U, d x ^ 2 := by
    simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq U (fun _ : α => (1 : ℝ)) d
  rw [hsum, hsum₂] at hcs
  exact_mod_cast hcs

/-- In a window with ≤ N available points, let m count the selected
clusters of size ≥ r, with off-diagonal intersections bounded by k.
Then (mr)² ≤ N m (N + mk). -/
theorem packing_moment {k r N : ℕ} (U : Finset α) (G : Finset (Finset α))
    (hn : U.card ≤ N) (hu : ∀ A ∈ G, A ⊆ U) (hr : ∀ A ∈ G, r ≤ A.card)
    (hs : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card < k) :
    (G.card * r) ^ 2 ≤ N * (G.card * (N + G.card * k)) := by
  have hsize : G.card * r ≤ ∑ A ∈ G, A.card := by
    simpa using (Finset.sum_le_sum hr)
  have hrow (A : Finset α) (ha : A ∈ G) :
      (∑ B ∈ G, (A ∩ B).card) ≤ N + G.card * k := by
    rw [← Finset.add_sum_erase G (fun B => (A ∩ B).card) ha, Finset.inter_self]
    refine add_le_add ((Finset.card_le_card (hu A ha)).trans hn) ?_
    calc
      _ ≤ ∑ _B ∈ G.erase A, k := by
        refine Finset.sum_le_sum fun B hb => ?_
        obtain ⟨hne,hb'⟩ := Finset.mem_erase.mp hb
        exact (hs A ha B hb' (Ne.symm hne)).le
      _ = (G.erase A).card * k := by simp
      _ ≤ _ := Nat.mul_le_mul_right k (Finset.card_le_card (Finset.erase_subset A G))
  refine le_trans (Nat.pow_le_pow_left hsize 2) ((incidence_cs U G hu).trans ?_)
  exact Nat.mul_le_mul hn (by simpa using (Finset.sum_le_sum hrow))

/-- Absorb small intersections and cancel the number of selected
clusters only in the nonempty case. -/
theorem packing_multiplicity {k r N : ℕ} (U : Finset α) (G : Finset (Finset α))
    (hn : U.card ≤ N) (hu : ∀ A ∈ G, A ⊆ U) (hr : ∀ A ∈ G, r ≤ A.card)
    (hs : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card < k)
    (hgap : 2 * N * k ≤ r ^ 2) :
    G.card * r ^ 2 ≤ 2 * N ^ 2 := by
  by_cases he : G.card = 0
  · rw [he,zero_mul]
    exact Nat.zero_le _
  have h := packing_moment U G hn hu hr hs
  have h' := Nat.mul_le_mul_left (G.card ^ 2) hgap
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero he)
  have hsum : G.card * (G.card * r ^ 2) + G.card * (G.card * r ^ 2) ≤
      G.card * (2 * N ^ 2) + G.card * (G.card * r ^ 2) := by
    calc
      _ = 2 * (G.card * r) ^ 2 := by ring
      _ ≤ 2 * (N * (G.card * (N + G.card * k))) := Nat.mul_le_mul_left 2 h
      _ = G.card * (2 * N ^ 2) + G.card ^ 2 * (2 * N * k) := by ring
      _ ≤ G.card * (2 * N ^ 2) + G.card ^ 2 * r ^ 2 := add_le_add le_rfl h'
      _ = _ := by ring
  omega

private theorem membership_sum {B : Finset (Finset α)} {M : ℕ}
    (hb : B.card ≤ M) (G : Finset (Finset α)) (c : ℕ) :
    (∑ T ∈ G, if T ∈ B then c else 0) ≤ M * c := by
  have he : (∑ T ∈ G, if T ∈ B then c else 0) =
      (G.filter fun T => T ∈ B).card * c := by rw [← Finset.sum_filter]; simp
  rw [he]
  exact Nat.mul_le_mul_right c ((Finset.card_le_card
    (show G.filter (fun T => T ∈ B) ⊆ B from fun _ h => (Finset.mem_filter.mp h).2)).trans hb)

/-- Every nonempty off-diagonal intersection can be charged to a window
meeting both clusters. This bounds even the sum with multiplicities. -/
theorem overlapCost_windows {G : Finset (Finset α)} {k M : ℕ}
    (W : Finset (Finset α)) (near : Finset α → Finset (Finset α))
    (hs : ∀ T ∈ G, ∀ S ∈ G, T ≠ S → (T ∩ S).card < k)
    (hcover : ∀ T ∈ G, ∀ x ∈ T, ∃ w ∈ W, x ∈ w)
    (hnear : ∀ w ∈ W, ∀ T ∈ G, ∀ x ∈ w, x ∈ T → T ∈ near w)
    (hM : ∀ w ∈ W, (near w).card ≤ M) :
    overlapCost G ≤ W.card * (M * (M * k)) := by
  let cost (w T S : Finset α) := if T ∈ near w then (if S ∈ near w then k else 0) else 0
  have hpair (T : Finset α) (hT : T ∈ G) (S : Finset α) (hS : S ∈ G.erase T) :
      (T ∩ S).card ≤ ∑ w ∈ W, cost w T S := by
    by_cases he : (T ∩ S).Nonempty
    · obtain ⟨x,hx⟩ := he
      obtain ⟨hxT,hxS⟩ := Finset.mem_inter.mp hx
      obtain ⟨hne,hSG⟩ := Finset.mem_erase.mp hS
      obtain ⟨w,hw,hxw⟩ := hcover T hT x hxT
      refine le_trans ?_ (Finset.single_le_sum (f := fun v => cost v T S)
        (fun _ _ => Nat.zero_le _) hw)
      simp only [cost, hnear w hw T hT x hxw hxT, hnear w hw S hSG x hxw hxS, ite_true]
      exact (hs T hT S hSG (Ne.symm hne)).le
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]
      exact Nat.zero_le _
  have hrow (T : Finset α) (hT : T ∈ G) :
      (∑ S ∈ G.erase T, (T ∩ S).card) ≤
        ∑ w ∈ W, if T ∈ near w then M * k else 0 := by
    refine (Finset.sum_le_sum (hpair T hT)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w hw => ?_
    by_cases ht : T ∈ near w
    · simp only [cost,ht,ite_true]
      exact membership_sum (hM w hw) _ _
    · simp [cost,ht]
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _w ∈ W, M * (M * k) := Finset.sum_le_sum fun w hw => membership_sum (hM w hw) _ _
    _ = _ := by simp

/-- A single local packing estimate controls the excess cover size and
the points lost from regularity. U w is the set of locations available
to the selected clusters whose envelopes meet window w. -/
theorem cover_window_bounds {F G : Finset (Finset α)} {k r N M : ℕ}
    (hp : Packing F G k) (hk : k ≤ r) (hr : 0 < r)
    (hsize : ∀ T ∈ F, r ≤ T.card)
    (W : Finset (Finset α)) (near : Finset α → Finset (Finset α))
    (U : Finset α → Finset α)
    (hcover : ∀ T ∈ G, ∀ x ∈ envelope F k T, ∃ w ∈ W, x ∈ w)
    (hnear : ∀ w ∈ W, ∀ T ∈ G, ∀ x ∈ w, x ∈ envelope F k T → T ∈ near w)
    (hsub : ∀ w ∈ W, near w ⊆ G)
    (hu : ∀ w ∈ W, ∀ T ∈ near w, T ⊆ U w) (hn : ∀ w ∈ W, (U w).card ≤ N)
    (hgap : 2 * N * k ≤ r ^ 2) (hM : 2 * N ^ 2 ≤ M * r ^ 2) :
    overlapCost G ≤ W.card * (M * (M * k)) ∧
    (thinOverlap G (envelope F k) k).card ≤ W.card * (M * (M * k)) := by
  have hlocal (w : Finset α) (hw : w ∈ W) : (near w).card ≤ M := by
    apply le_of_mul_le_mul_right _ (pow_pos hr 2)
    exact (packing_multiplicity (U w) (near w) (hn w hw) (hu w hw)
      (fun T ht => hsize T (hp.subset (hsub w hw ht)))
      (fun A ha B hb => hp.sparse A (hsub w hw ha) B (hsub w hw hb)) hgap).trans hM
  have he (T : Finset α) (ht : T ∈ G) : T ⊆ envelope F k T := by
    have h : k ≤ (T ∩ T).card := by rw [Finset.inter_self]; exact hk.trans (hsize T (hp.subset ht))
    exact fun _ hx => Finset.mem_biUnion.mpr ⟨T,Finset.mem_filter.mpr ⟨hp.subset ht,h⟩,hx⟩
  exact ⟨overlapCost_windows W near hp.sparse
    (fun T ht x hx => hcover T ht x (he T ht hx))
    (fun w hw T ht x hxw hx => hnear w hw T ht x hxw (he T ht hx)) hlocal,
    thinOverlap_windows k W near hcover hnear hlocal⟩

end SarnakK.RobustSet
