module

public import SarnakK.ClosedWalkCount

/-!
# Deterministic rows in the surviving prime graph

The permitted moves at x are the ordered pairs (q,p) of labels of
the outgoing edges. The transition outside the permitted row fixes
x. Every permitted transition is witnessed by an actual retained edge.
Separation of centres rules out collisions when counting the moves.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical NumberField

variable {α V J : Type} (E : Finset (α × α)) (z : α → V) (p : α → J) (S : Finset V)

def walkRow (x : V) : Finset (J × J) :=
  (outgoing E z S x).image fun f => (p f.1,p f.2)

def walkTarget (x : V) (e : J × J) : V :=
  if h : ∃ f ∈ outgoing E z S x, (p f.1,p f.2) = e then
    z (Classical.choose h).2 else x

theorem walkRow_edge (x : V) (e : J × J) (he : e ∈ walkRow E z p S x) :
    ∃ a b, (a,b) ∈ E ∧ z a ∈ S ∧ z b ∈ S ∧ z a = x ∧
      (p a,p b) = e ∧ z b = walkTarget E z p S x e := by
  have h : ∃ f ∈ outgoing E z S x, (p f.1,p f.2) = e := Finset.mem_image.mp he
  rw [walkTarget, dite_eq_left h]
  obtain ⟨ho,he'⟩ := Classical.choose_spec h
  obtain ⟨hi,hx⟩ := Finset.mem_filter.mp ho
  obtain ⟨hf,ha,hb⟩ := Finset.mem_filter.mp hi
  exact ⟨(Classical.choose h).1,(Classical.choose h).2,hf,ha,hb,hx,he',rfl⟩

/-- Transfer an arbitrary retained-edge statement, including the
terminal lattice equation, to the deterministic transition. -/
theorem walkRow_transfer (R : V → (J × J) → V → Prop)
    (h : ∀ a b, (a,b) ∈ E → z a ∈ S → z b ∈ S → R (z a) (p a,p b) (z b))
    (x : V) (e : J × J) (he : e ∈ walkRow E z p S x) :
    R x e (walkTarget E z p S x e) := by
  obtain ⟨a,b,hab,ha,hb,hx,hp,hy⟩ := walkRow_edge E z p S x e he
  have hh := h a b hab ha hb
  rwa [hx,hp,hy] at hh

variable {X : Type} [Fintype X]

section
variable [Fintype α] {v : α → X → ℂ}

theorem walkRow_inj (he : E ⊆ active v)
    (hz : ∀ a b, z a = z b → p a = p b → a = b)
    (ht : UniqueTargets v p) (x : V) :
    Set.InjOn (fun f : α × α => (p f.1,p f.2)) ↑(outgoing E z S x) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
  obtain ⟨hab',ha⟩ := Finset.mem_filter.mp hab
  obtain ⟨hcd',hc⟩ := Finset.mem_filter.mp hcd
  have eq : a = c := hz a c (ha.trans hc.symm) (congrArg Prod.fst h)
  subst c
  exact Prod.ext rfl (ht a b d (he (Finset.mem_filter.mp hab').1)
    (he (Finset.mem_filter.mp hcd').1) (congrArg Prod.snd h))

theorem walkRow_card (he : E ⊆ active v)
    (hz : ∀ a b, z a = z b → p a = p b → a = b)
    (ht : UniqueTargets v p) (x : V) :
    (walkRow E z p S x).card = (outgoing E z S x).card :=
  Finset.card_image_iff.mpr (walkRow_inj E z p S he hz ht x)

theorem walkTarget_of_edge (he : E ⊆ active v)
    (hz : ∀ a b, z a = z b → p a = p b → a = b)
    (ht : UniqueTargets v p) {a b : α} (hab : (a,b) ∈ E)
    (ha : z a ∈ S) (hb : z b ∈ S) :
    (p a,p b) ∈ walkRow E z p S (z a) ∧
    walkTarget E z p S (z a) (p a,p b) = z b := by
  have ho : (a,b) ∈ outgoing E z S (z a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hab,ha,hb⟩,rfl⟩
  have hr : (p a,p b) ∈ walkRow E z p S (z a) := Finset.mem_image.mpr ⟨(a,b),ho,rfl⟩
  obtain ⟨c,d,hcd,hc,hd,hx,hl,hy⟩ := walkRow_edge E z p S _ _ hr
  have ho' : (c,d) ∈ outgoing E z S (z a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcd,hc,hd⟩,hx⟩
  have hpair : (c,d) = (a,b) := walkRow_inj E z p S he hz ht (z a) ho' ho hl
  exact ⟨hr,hy.symm.trans (congrArg (fun f : α × α => z f.2) hpair)⟩

end

variable {K : Type} [Field K] [NumberField K] {A P : Finset (𝓞 K)}

def primeRow (G : Finset ((↥A × ↥P) × (↥A × ↥P))) (B : Finset (𝓞 K)) :=
  walkRow G (fun a => a.1.val) (fun a => a.2.val) B

def primeGo (G : Finset ((↥A × ↥P) × (↥A × ↥P))) (B : Finset (𝓞 K)) :=
  walkTarget G (fun a => a.1.val) (fun a => a.2.val) B

omit [NumberField K] in
/-- Both cardinality and admissibility survive passing to any subgraph. -/
theorem prime_walk_rows (v : ↥A × ↥P → X → ℂ) (m : X → 𝓞 K)
    {Q h r τ : ℝ} {H : ℕ} (hr : 0 < r)
    (hgap : 4 * Q * h < r * H) (hsep : SeparatedCentres A H)
    (hp : ∀ q ∈ P, ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hl : ∀ q ∈ P, ∀ φ : K →+* ℂ, r ≤ ‖φ (q : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((a.2.val * m x : 𝓞 K) : K) - φ (a.1.val : K)‖ ≤ h)
    (G : Finset ((↥A × ↥P) × (↥A × ↥P))) (hG : G ⊆ primeEdges v τ)
    (B : Finset (𝓞 K)) :
    (∀ x, (primeRow G B x).card = (outgoing G (fun a => a.1.val) B x).card) ∧
    (∀ x ∈ B, ∀ e ∈ primeRow G B x, e.1 ∈ P ∧ e.2 ∈ P ∧
      rationalBelow e.1 ≠ rationalBelow e.2 ∧ primeGo G B x e ∈ B) := by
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
  refine ⟨walkRow_card G i q B ha
    (fun _ _ he hf => Prod.ext (Subtype.ext he) (Subtype.ext hf)) hu,?_⟩
  intro x _ e he
  refine walkRow_transfer G i q B (fun _ f y => f.1 ∈ P ∧ f.2 ∈ P ∧
    rationalBelow f.1 ≠ rationalBelow f.2 ∧ y ∈ B) ?_ x e he
  intro a b hab _ hb
  exact ⟨a.2.property,b.2.property,
    ((graph_spec (v := v) (lab := fun a => rationalBelow a.2.val)
      (τ := τ) (e := (a,b))).mp (hG hab)).2.1,hb⟩

/-- With minimum degree t N² / 2, spend at most t N² / 4 avoiding
the opposite column. Compare the remaining path count to the total
capacity for a single ratio per terminal vertex. -/
theorem prime_closed_walks {R : Type} (v : ↥A × ↥P → X → ℂ) (m : X → 𝓞 K)
    {Q h r τ : ℝ} {H : ℕ} (hr : 0 < r)
    (hgap : 4 * Q * h < r * H) (hsep : SeparatedCentres A H)
    (hprime : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P)
    (hp : ∀ q ∈ P, ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hl : ∀ q ∈ P, ∀ φ : K →+* ℂ, r ≤ ‖φ (q : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((a.2.val * m x : 𝓞 K) : K) - φ (a.1.val : K)‖ ≤ h)
    (G : Finset ((↥A × ↥P) × (↥A × ↥P))) (hG : G ⊆ primeEdges v τ)
    (B : Finset (𝓞 K)) {t : ℝ} (ht : 0 ≤ t) {ℓ M : ℕ}
    (hdeg : ∀ x ∈ B, t * (P.card : ℝ) ^ 2 / 2 ≤
      ((outgoing G (fun a => a.1.val) B x).card : ℝ))
    (hcost : 2 * (ℓ : ℝ) * Module.finrank ℚ K * P.card ≤ t * (P.card : ℝ) ^ 2 / 4)
    (x : 𝓞 K) (hx : x ∈ B)
    (ratio : List (𝓞 K × 𝓞 K) → R)
    (hcount : ∀ F : Finset (List (𝓞 K × 𝓞 K)),
      (∀ w ∈ F, w.length = ℓ ∧ columnSafe P w) →
      (∀ w ∈ F, ∀ u ∈ F, ratio w = ratio u) → F.card ≤ M)
    (hbig : (B.card : ℝ) * M < (t * (P.card : ℝ) ^ 2 / 4) ^ ℓ) :
    ∃ w u : List (𝓞 K × 𝓞 K), w.length = ℓ ∧ u.length = ℓ ∧
      columnSafe P w ∧ columnSafe P u ∧
      walkOK (primeRow G B) (primeGo G B) x w ∧ walkOK (primeRow G B) (primeGo G B) x u ∧
      walkEnd (primeGo G B) x w ∈ B ∧
      walkEnd (primeGo G B) x w = walkEnd (primeGo G B) x u ∧ ratio w ≠ ratio u := by
  obtain ⟨hcard,hrow⟩ := prime_walk_rows v m hr hgap hsep hp hl hs G hG B
  refine closed_walk_collision P B (primeRow G B) (primeGo G B) hprime hinj hrow
    (ℓ := ℓ) (b := t * (P.card : ℝ) ^ 2 / 4) (by positivity) ?_ x hx ratio hcount hbig
  intro y hy
  rw [hcard y]
  linarith only [hcost,hdeg y hy]

end SarnakK.Overlap
