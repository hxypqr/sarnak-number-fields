module

public import SarnakK.LiftDeletion
public import SarnakK.ForbiddenColours

/-!
# Colours in the covering and transport arguments

The occupancy cap is local to the cluster or regular union. It gives
distinct-colour witnesses for the common-neighbour rule and bounds the
loss from marked colours at either endpoint of a retained edge. The
correspondence for that edge can use its own pair of labels.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V α ι : Type}

/-- At most d labelled points of each colour. -/
def colourCap (χ : α → ι) (d : ℕ) (A : Finset α) : Prop :=
  ∀ c, (A.filter fun a => χ a = c).card ≤ d

theorem colourCap_mono {χ : α → ι} {d : ℕ} {A B : Finset α}
    (hc : colourCap χ d A) (hB : B ⊆ A) : colourCap χ d B := by
  intro c
  refine (Finset.card_le_card ?_).trans (hc c)
  intro a ha
  obtain ⟨ha,h⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hB ha,h⟩

/-- The loss is proportional to the number of forbidden colours, even
if several colours in the list are absent. -/
theorem colourCap_marked {χ : α → ι} {d : ℕ} {A : Finset α}
    (hc : colourCap χ d A) (X : Finset ι) :
    (A.filter fun a => χ a ∈ X).card ≤ X.card * d := by
  let F (c : ι) := A.filter fun a => χ a = c
  refine le_trans (Finset.card_le_card ?_) (Finset.card_biUnion_le_card_mul X F d
    (fun c _ => hc c))
  intro a ha
  obtain ⟨ha,h⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_biUnion.mpr ⟨χ a,h,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩

/-- Pick a representative for every colour met by A. No nonempty
hypothesis on the ambient type is needed. -/
theorem colour_representatives (χ : α → ι) (A : Finset α) :
    ∃ F ⊆ A, Set.InjOn χ ↑F ∧ F.card = (A.image χ).card := by
  let T := A.image χ
  have h (c : ↥T) : ∃ a ∈ A, χ a = c.val := Finset.mem_image.mp c.property
  choose f hf hg using h
  have hi : Function.Injective f := by
    intro c d e
    exact Subtype.ext ((hg c).symm.trans ((congrArg χ e).trans (hg d)))
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
    exact hf c
  · intro a ha b hb he
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb
    rw [hg, hg] at he
    exact congrArg f (Subtype.ext he)
  · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_coe]

theorem colourCap_distinct {χ : α → ι} {d k : ℕ} {A : Finset α}
    (hc : colourCap χ d A) (hk : k * d < A.card) :
    ∃ F ⊆ A, Set.InjOn χ ↑F ∧ k < F.card := by
  have h : A.filter (fun a => χ a ∈ A.image χ) = A := by
    ext a
    exact ⟨fun ha => (Finset.mem_filter.mp ha).1,
      fun ha => Finset.mem_filter.mpr ⟨ha, Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩⟩
  have hs := colourCap_marked hc (A.image χ)
  rw [h] at hs
  obtain ⟨F,hF,hi,hcF⟩ := colour_representatives χ A
  refine ⟨F,hF,hi,?_⟩
  rw [hcF]
  exact lt_of_not_ge fun h' => hk.not_ge (hs.trans (Nat.mul_le_mul_right d h'))

/-- A half-sized common neighbourhood suffices for any rule requiring
more than k pairwise distinct colours. -/
theorem common_colours {χ : α → ι} {d k : ℕ} {W : Finset α}
    (hc : colourCap χ d W) (hk : 2 * (k * d) < W.card)
    (D : α → α → Prop) {a b : α}
    (h : W.card ≤ 2 * (W.filter fun v => D a v ∧ D b v).card) :
    ∃ F ⊆ W, Set.InjOn χ ↑F ∧ k < F.card ∧ ∀ v ∈ F, D a v ∧ D b v := by
  let S := W.filter fun v => D a v ∧ D b v
  have hs : S ⊆ W := Finset.filter_subset _ _
  have hsize : k * d < S.card := by
    change W.card ≤ 2 * S.card at h
    omega
  obtain ⟨F,hF,hi,hcF⟩ := colourCap_distinct (colourCap_mono hc hs) hsize
  exact ⟨F,hF.trans hs,hi,hcF,fun v hv => (Finset.mem_filter.mp (hF hv)).2⟩

/-- Transport with the geometric rule stated on an actual collection
of different-colour common neighbours. -/
theorem transport_by_colours {x y : V} {j d k : ℕ} {w : ℝ}
    (z : V → α) (R : ℕ → α → α → Prop) (M D : α → α → Prop)
    (A W : Finset α) (hW : W ⊆ A) (hx : z x ∈ W)
    (hw : w * A.card ≤ (W.card : ℝ))
    (f : α → α) (hf : Set.InjOn f ↑W) (hy : f (z x) = z y)
    (hM : ∀ a ∈ W, M a (f a))
    (hrow : 4 * (W.filter fun b => ¬ D (z x) b).card ≤ W.card)
    (hpairs : 8 * (∑ a ∈ W, (W.filter fun b => ¬ D a b).card) ≤ W.card ^ 2)
    (χ : α → ι) (hc : colourCap χ d A) (hk : 2 * (k * d) < W.card)
    (hcommon : ∀ a ∈ W, ∀ b ∈ W, ∀ F ⊆ W, Set.InjOn χ ↑F → k < F.card →
      (∀ v ∈ F, D a v ∧ D b v) → R j (f a) (f b)) :
    ∃ B, cluster z R y j B ∧ (w / 2) * A.card ≤ (B.card : ℝ) ∧ linked M A B := by
  refine cluster_transport z R M D A W hW hx hw f hf hy hM hrow hpairs ?_
  intro a ha b hb h
  obtain ⟨F,hF,hi,hn,hd⟩ := common_colours (colourCap_mono hc hW) hk D h
  exact hcommon a ha b hb F hF hi hn hd

open scoped NumberField in
/-- Pass from occupancy per element label to occupancy over one rational
prime, using the actual principal prime ideals in the label window. -/
theorem prime_colourCap {K : Type} [Field K] [NumberField K] {d : ℕ}
    {A : Finset α} (p : α → 𝓞 K) (P : Finset (𝓞 K))
    (hp : ∀ a ∈ A, p a ∈ P) (hc : colourCap p d A)
    (hprime : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P) :
    colourCap (fun a => rationalBelow (p a)) (Module.finrank ℚ K * d) A := by
  intro c
  have hm : (Overlap.markedLabels P {c}).card ≤ Module.finrank ℚ K := by
    simpa only [Finset.card_singleton, one_mul] using
      Overlap.markedLabels_card P {c} hprime hinj
  refine le_trans (Finset.card_le_card ?_) ((colourCap_marked hc (Overlap.markedLabels P {c})).trans
    (Nat.mul_le_mul_right d hm))
  intro a ha
  obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha, Finset.mem_filter.mpr ⟨hp a ha, Finset.mem_singleton.mpr he⟩⟩

variable [Fintype α]

/-- Union of all sufficiently large clusters through z x up to the last
radius index. Regularity of the point is a separate geometric property. -/
def regularUnion (z : V → α) (R : ℕ → α → α → Prop) (J : ℕ) (r : ℝ) (x : V) : Finset α :=
  Finset.univ.filter fun a =>
    ∃ i ≤ J, ∃ S, cluster z R x i S ∧ r ≤ (S.card : ℝ) ∧ a ∈ S

theorem cluster_subset_regular {z : V → α} {R : ℕ → α → α → Prop} {x : V}
    {i J : ℕ} {r : ℝ} {S : Finset α}
    (hS : cluster z R x i S) (hi : i ≤ J) (hr : r ≤ (S.card : ℝ)) :
    S ⊆ regularUnion z R J r x :=
  fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,S,hS,hr,ha⟩

theorem stored_member {z : V → α} {R : ℕ → α → α → Prop} {x : V}
    {n J d : ℕ} {u r : ℝ}
    (hs : stored (cluster z R) n u x) (hn : n ≤ J) (hr : r ≤ u)
    (χ : α → ι) (X : Finset ι) (hc : colourCap χ d (regularUnion z R J r x))
    (hX : ((X.card * d : ℕ) : ℝ) < u) :
    ∃ a ∈ regularUnion z R J r x, χ a ∉ X := by
  obtain ⟨i,hi,S,hS,hsize⟩ := hs
  have hu := cluster_subset_regular hS (hi.trans hn) (hr.trans hsize)
  have hlt : X.card * d < S.card := Nat.cast_lt.mp (hX.trans_le hsize)
  by_contra hno
  have hsub : S ⊆ (regularUnion z R J r x).filter fun a => χ a ∈ X := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨hu ha, Classical.byContradiction fun h => hno ⟨a,hu ha,h⟩⟩
  exact hlt.not_ge ((Finset.card_le_card hsub).trans (colourCap_marked hc X))

/-- The final check applies the two colour exclusions inside the actual
regular unions. The unions themselves are never transported. -/
theorem regular_edge {z : V → α} {R : ℕ → α → α → Prop} {q b u r : ℝ}
    {x y : V} {M : α → α → Prop} {d : ℕ}
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hb' : b ≤ 1) (hq : q ≤ u * b) (hcut : r ≤ q)
    (hs : stored (cluster z R) 10 u x) (hr : transportReady z R q b x y M)
    (χ : α → ι) (X Y : Finset ι)
    (hx : colourCap χ d (regularUnion z R 12 r x))
    (hy : colourCap χ d (regularUnion z R 12 r y))
    (hn : ((X.card * d + Y.card * d : ℕ) : ℝ) < q) :
    ∃ a ∈ regularUnion z R 12 r x, ∃ v ∈ regularUnion z R 12 r y,
      χ a ∉ X ∧ χ v ∉ Y ∧ M a v := by
  let F := (regularUnion z R 12 r x).filter fun a => χ a ∈ X
  let G := (regularUnion z R 12 r y).filter fun a => χ a ∈ Y
  have hbad : ((F.card + G.card : ℕ) : ℝ) < q := lt_of_le_of_lt
    (Nat.cast_le.mpr (add_le_add (colourCap_marked hx X) (colourCap_marked hy Y))) hn
  obtain ⟨j,hj,A,B,hA,hB,ha,hv,a,haA,v,hvB,hF,hG,hM⟩ :=
    check_transport hu hb hb' hq hs hr F G hbad
  have hx' : a ∈ regularUnion z R 12 r x :=
    cluster_subset_regular hA (by omega) (hcut.trans ha) haA
  have hy' : v ∈ regularUnion z R 12 r y :=
    cluster_subset_regular hB (by omega) (hcut.trans hv) hvB
  exact ⟨a,hx',v,hy',fun h => hF (Finset.mem_filter.mpr ⟨hx',h⟩),
    fun h => hG (Finset.mem_filter.mpr ⟨hy',h⟩),hM⟩

/-- A retained edge after the reachability deletion has a corresponding
unmarked pair for its own relation M. Earlier steps use only existence
of one eligible transport per pair of centres. -/
theorem retained_edge_colours {z : V → α} {R : ℕ → α → α → Prop} {q a b u r : ℝ}
    {x y : V} {M : α → α → Prop} {d : ℕ}
    (hu : 0 ≤ u) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hq : q ≤ u * a ^ 4 * b ^ 7) (hcut : r ≤ q)
    (c : V → V → ℕ) (hs : ∀ s t, 0 < c s t → ∃ D, transportReady z R q a s t D)
    (K : V → V → ℝ) (hw : ∀ s t, 0 < K s t → ∃ D, transportReady z R q b t s D)
    (A Z : Finset V) (hA : ∀ s ∈ A, stored (cluster z R) 0 u s)
    (hret : 0 < onSet K (Z.filter ((spread K)^[6] (reached c A 4))) x y)
    (hr : 0 < K x y → transportReady z R q b x y M)
    (χ : α → ι) (X Y : Finset ι)
    (hx : colourCap χ d (regularUnion z R 12 r x))
    (hy : colourCap χ d (regularUnion z R 12 r y))
    (hn : ((X.card * d + Y.card * d : ℕ) : ℝ) < q) :
    ∃ s ∈ regularUnion z R 12 r x, ∃ t ∈ regularUnion z R 12 r y,
      χ s ∉ X ∧ χ t ∉ Y ∧ M s t := by
  unfold onSet at hret
  split at hret
  · rename_i hmem
    have hstore := lift_storage hu ha ha' hb hb' hq c hs K hw A hA x
      (Finset.mem_filter.mp hmem.1).2
    have hq' : q ≤ u * a ^ 4 * b ^ 6 * b := by
      rw [mul_assoc (u * a ^ 4), ← pow_succ]
      exact hq
    exact regular_edge (by positivity) hb hb' hq' hcut hstore (hr hret) χ X Y hx hy hn
  · exact (lt_irrefl _ hret).elim

end SarnakK.RobustSet
