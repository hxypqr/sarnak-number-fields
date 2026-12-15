module

public import SarnakK.ForbiddenColours

/-!
# Paths with disjoint rational colours in their two columns

Use the ordered pair (q,p) as the edge label. At each vertex its row
lists the permitted pairs and the pair determines the next vertex.
The two columns may have repetitions within a column. At a branching
step only the colours of the opposite prefix column are excluded.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical NumberField BigOperators

variable {V J R : Type}

def walkEnd (go : V → J → V) : V → List J → V
  | x, [] => x
  | x, e :: w => walkEnd go (go x e) w

def walkOK (row : V → Finset J) (go : V → J → V) : V → List J → Prop
  | _, [] => True
  | x, e :: w => e ∈ row x ∧ walkOK row go (go x e) w

/-- A collision with distinct ratios follows from an upper bound
on every constant-ratio subfamily. -/
theorem endpoint_collision (F : Finset J) (S : Finset V) (dest : J → V)
    (ratio : J → R) (hdest : ∀ w ∈ F, dest w ∈ S) {B : ℕ}
    (hcount : ∀ A ⊆ F, (∀ w ∈ A, ∀ v ∈ A, ratio w = ratio v) → A.card ≤ B)
    (hbig : S.card * B < F.card) :
    ∃ w ∈ F, ∃ v ∈ F, dest w = dest v ∧ ratio w ≠ ratio v := by
  by_contra hn
  let fibre (y : V) := F.filter fun w => dest w = y
  have hc (y : V) (_ : y ∈ S) : (fibre y).card ≤ B := by
    refine hcount _ (Finset.filter_subset _ _) ?_
    intro w hw v hv
    obtain ⟨hw',he⟩ := Finset.mem_filter.mp hw
    obtain ⟨hv',hf⟩ := Finset.mem_filter.mp hv
    by_contra hne
    exact hn ⟨w,hw',v,hv',he.trans hf.symm,hne⟩
  have hsub : F ⊆ S.biUnion fibre := fun w hw =>
    Finset.mem_biUnion.mpr ⟨dest w, hdest w hw, Finset.mem_filter.mpr ⟨hw,rfl⟩⟩
  exact hbig.not_ge ((Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul _ _ B hc))

variable {K : Type} [Field K] [NumberField K]

def columnSafe (P : Finset (𝓞 K)) (w : List (𝓞 K × 𝓞 K)) : Prop :=
  (∀ e ∈ w, e.1 ∈ P ∧ e.2 ∈ P) ∧
    Disjoint (labelColours (w.map Prod.fst)) (labelColours (w.map Prod.snd))

def columnClear (C D : Finset ℕ) (w : List (𝓞 K × 𝓞 K)) : Prop :=
  Disjoint (labelColours (w.map Prod.fst)) D ∧
    Disjoint (labelColours (w.map Prod.snd)) C

def clearPairs (E : Finset (𝓞 K × 𝓞 K)) (C D : Finset ℕ) :=
  E.filter fun e => rationalBelow e.1 ∉ D ∧ rationalBelow e.2 ∉ C

omit [NumberField K] in
theorem columns_cons {P : Finset (𝓞 K)} {C D : Finset ℕ}
    {e : 𝓞 K × 𝓞 K} {w : List (𝓞 K × 𝓞 K)}
    (he : e.1 ∈ P ∧ e.2 ∈ P) (hne : rationalBelow e.1 ≠ rationalBelow e.2)
    (h₁ : rationalBelow e.1 ∉ D) (h₂ : rationalBelow e.2 ∉ C)
    (hw : columnSafe P w)
    (hc : columnClear (insert (rationalBelow e.1) C) (insert (rationalBelow e.2) D) w) :
    columnSafe P (e :: w) ∧ columnClear C D (e :: w) := by
  obtain ⟨hmem,hdis⟩ := hw
  obtain ⟨hl,hr⟩ := hc
  simp only [columnSafe, columnClear, List.map_cons, labelColours]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact he
    · exact hmem a h
  · refine Finset.disjoint_left.mpr fun c ha hb => ?_
    rcases Finset.mem_insert.mp ha with ha | ha
    · rcases Finset.mem_insert.mp hb with hb | hb
      · exact hne (ha.symm.trans hb)
      · exact Finset.disjoint_left.mp hr hb (Finset.mem_insert.mpr (.inl ha))
    · rcases Finset.mem_insert.mp hb with hb | hb
      · exact Finset.disjoint_left.mp hl ha (Finset.mem_insert.mpr (.inl hb))
      · exact Finset.disjoint_left.mp hdis ha hb
  · refine Finset.disjoint_left.mpr fun c ha hb => ?_
    rcases Finset.mem_insert.mp ha with ha | ha
    · exact h₁ (ha ▸ hb)
    · exact Finset.disjoint_left.mp hl ha (Finset.mem_insert.mpr (.inr hb))
  · refine Finset.disjoint_left.mpr fun c ha hb => ?_
    rcases Finset.mem_insert.mp ha with ha | ha
    · exact h₂ (ha ▸ hb)
    · exact Finset.disjoint_left.mp hr ha (Finset.mem_insert.mpr (.inr hb))

/-- The loss is linear in the two prefix lengths and in the number
of labels. The field degree bounds rational colour multiplicity. -/
theorem clearPairs_card (P : Finset (𝓞 K))
    (hprime : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P)
    (E : Finset (𝓞 K × 𝓞 K)) (hE : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P)
    (C D : Finset ℕ) {ℓ : ℕ} (hC : C.card ≤ ℓ) (hD : D.card ≤ ℓ) :
    E.card ≤ (clearPairs E C D).card + 2 * ℓ * Module.finrank ℚ K * P.card := by
  have hsub : E ⊆ clearPairs E C D ∪
      ((markedLabels P D ×ˢ P) ∪ (P ×ˢ markedLabels P C)) := by
    intro e he
    obtain ⟨ha,hb⟩ := hE e he
    by_cases hd : rationalBelow e.1 ∈ D
    · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha,hd⟩,hb⟩))))
    by_cases hc : rationalBelow e.2 ∈ C
    · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
        (Finset.mem_product.mpr ⟨ha,Finset.mem_filter.mpr ⟨hb,hc⟩⟩))))
    exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨he,hd,hc⟩))
  have hl := (markedLabels_card P D hprime hinj).trans (Nat.mul_le_mul_right _ hD)
  have hr := (markedLabels_card P C hprime hinj).trans (Nat.mul_le_mul_right _ hC)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add le_rfl ((Finset.card_union_le _ _).trans ?_)))
  rw [Finset.card_product, Finset.card_product]
  refine (add_le_add (Nat.mul_le_mul_right P.card hl) (Nat.mul_le_mul_left P.card hr)).trans_eq ?_
  ring

variable (P : Finset (𝓞 K)) (S : Finset V)
    (row : V → Finset (𝓞 K × 𝓞 K)) (go : V → (𝓞 K × 𝓞 K) → V)
    (hprime : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P)
    (hrow : ∀ x ∈ S, ∀ e ∈ row x, e.1 ∈ P ∧ e.2 ∈ P ∧
      rationalBelow e.1 ≠ rationalBelow e.2 ∧ go x e ∈ S)
    {ℓ : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hmin : ∀ x ∈ S, b + 2 * (ℓ : ℝ) * Module.finrank ℚ K * P.card ≤ ((row x).card : ℝ))

include hprime hinj hrow hb hmin in
theorem clear_walk_family (n : ℕ) (x : V) (hx : x ∈ S) (C D : Finset ℕ)
    (hC : C.card + n ≤ ℓ) (hD : D.card + n ≤ ℓ) :
    ∃ F : Finset (List (𝓞 K × 𝓞 K)), b ^ n ≤ (F.card : ℝ) ∧
      ∀ w ∈ F, w.length = n ∧ columnSafe P w ∧ columnClear C D w ∧
        walkOK row go x w ∧ walkEnd go x w ∈ S := by
  induction n generalizing x C D with
  | zero =>
    refine ⟨{[]},by simp,?_⟩
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    simp [columnSafe, columnClear, labelColours, walkOK, walkEnd, hx]
  | succ n ih =>
    let A := clearPairs (row x) C D
    have hA : b ≤ (A.card : ℝ) := by
      have hc : ((row x).card : ℝ) ≤ (A.card : ℝ) +
          2 * (ℓ : ℝ) * Module.finrank ℚ K * P.card := by
        exact_mod_cast clearPairs_card P hprime hinj (row x)
          (fun e he => ⟨(hrow x hx e he).1,(hrow x hx e he).2.1⟩) C D
          (ℓ := ℓ) (by omega) (by omega)
      linarith only [hc,hmin x hx]
    have branch (e : 𝓞 K × 𝓞 K) (he : e ∈ A) :
        ∃ F : Finset (List (𝓞 K × 𝓞 K)), b ^ n ≤ (F.card : ℝ) ∧
          ∀ w ∈ F, w.length = n ∧ columnSafe P w ∧
            columnClear (insert (rationalBelow e.1) C) (insert (rationalBelow e.2) D) w ∧
            walkOK row go (go x e) w ∧ walkEnd go (go x e) w ∈ S := by
      refine ih (go x e) (hrow x hx e (Finset.mem_filter.mp he).1).2.2.2
        (insert (rationalBelow e.1) C) (insert (rationalBelow e.2) D) ?_ ?_
      · have hc := Finset.card_insert_le (rationalBelow e.1) C
        omega
      · have hd := Finset.card_insert_le (rationalBelow e.2) D
        omega
    choose! F hsize hF using branch
    let extn (e : 𝓞 K × 𝓞 K) := (F e).image (List.cons e)
    refine ⟨A.biUnion extn,?_,?_⟩
    · rw [Finset.card_biUnion]
      · rw [Nat.cast_sum]
        calc
          _ = b * b ^ n := pow_succ' b n
          _ ≤ (A.card : ℝ) * b ^ n := mul_le_mul_of_nonneg_right hA (pow_nonneg hb n)
          _ = ∑ _e ∈ A, b ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := by
            refine Finset.sum_le_sum fun e he => ?_
            have hi : Function.Injective (List.cons e) := fun _ _ h => (List.cons.inj h).2
            unfold extn
            rw [Finset.card_image_of_injective _ hi]
            exact hsize e he
      · intro e _ f _ hne
        refine Finset.disjoint_left.mpr fun w he hf => ?_
        obtain ⟨u,_,hu⟩ := Finset.mem_image.mp he
        obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hf
        exact hne (List.cons.inj (hu.trans hv.symm)).1
    · intro w hw
      obtain ⟨e,he,hw'⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw'
      obtain ⟨hmem,h₁,h₂⟩ := Finset.mem_filter.mp he
      obtain ⟨ha,hb',hne,_⟩ := hrow x hx e hmem
      obtain ⟨hlen,hs,hc,hok,hdest⟩ := hF e he u hu
      obtain ⟨hs',hc'⟩ := columns_cons (e := e) ⟨ha,hb'⟩ hne h₁ h₂ hs hc
      refine ⟨by rw [List.length_cons, hlen],hs',hc',?_,?_⟩
      · rw [walkOK]
        exact ⟨hmem,hok⟩
      · rw [walkEnd]
        exact hdest

include hprime hinj hrow hb hmin in
theorem safe_walk_family (x : V) (hx : x ∈ S) :
    ∃ F : Finset (List (𝓞 K × 𝓞 K)), b ^ ℓ ≤ (F.card : ℝ) ∧
      ∀ w ∈ F, w.length = ℓ ∧ columnSafe P w ∧ walkOK row go x w ∧ walkEnd go x w ∈ S := by
  obtain ⟨F,hsize,hF⟩ := clear_walk_family P S row go hprime hinj hrow hb hmin
    ℓ x hx ∅ ∅ (by simp) (by simp)
  refine ⟨F,hsize,?_⟩
  intro w hw
  obtain ⟨hlen,hs,_,hok,hdest⟩ := hF w hw
  exact ⟨hlen,hs,hok,hdest⟩

include hprime hinj hrow hb hmin in
/-- The arithmetic count of label lists of a given ratio is separated
from the graph construction. Both resulting walks start at x and
terminate at the same surviving vertex. -/
theorem closed_walk_collision (x : V) (hx : x ∈ S)
    (ratio : List (𝓞 K × 𝓞 K) → R) {B : ℕ}
    (hcount : ∀ F : Finset (List (𝓞 K × 𝓞 K)),
      (∀ w ∈ F, w.length = ℓ ∧ columnSafe P w) →
      (∀ w ∈ F, ∀ v ∈ F, ratio w = ratio v) → F.card ≤ B)
    (hbig : (S.card : ℝ) * B < b ^ ℓ) :
    ∃ w v : List (𝓞 K × 𝓞 K), w.length = ℓ ∧ v.length = ℓ ∧ columnSafe P w ∧ columnSafe P v ∧
      walkOK row go x w ∧ walkOK row go x v ∧ walkEnd go x w ∈ S ∧
      walkEnd go x w = walkEnd go x v ∧ ratio w ≠ ratio v := by
  obtain ⟨F,hsize,hF⟩ := safe_walk_family P S row go hprime hinj hrow hb hmin x hx
  have hcard : S.card * B < F.card := by exact_mod_cast hbig.trans_le hsize
  have hf (A : Finset (List (𝓞 K × 𝓞 K))) (hA : A ⊆ F) :
      (∀ w ∈ A, ∀ v ∈ A, ratio w = ratio v) → A.card ≤ B := by
    intro heq
    refine hcount A ?_ heq
    intro w hw
    exact ⟨(hF w (hA hw)).1,(hF w (hA hw)).2.1⟩
  obtain ⟨w,hw,v,hv,he,hne⟩ := endpoint_collision F S (walkEnd go x) ratio
    (fun w hw => (hF w hw).2.2.2) hf hcard
  obtain ⟨hw₁,hw₂,hw₃,hw₄⟩ := hF w hw
  obtain ⟨hv₁,hv₂,hv₃,_⟩ := hF v hv
  exact ⟨w,v,hw₁,hv₁,hw₂,hv₂,hw₃,hv₃,hw₄,he,hne⟩

end SarnakK.Overlap
