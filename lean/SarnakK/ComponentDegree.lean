module

public import SarnakK.PrimeWalkRows
public import SarnakK.TorusMatrix

/-!
# Removing the colours dividing the maximal order

Rows store (q,p), with q acting on the source and p on the target.
The four-place relation used in the torus argument has arguments
(x,y,p,q). After deleting the two marked columns the reachable set is
closed under every surviving transition, so taking this component costs
no further labelled degree. For symmetric graphs it is the connected
component of the maximizing vertex.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical NumberField BigOperators

variable {K V : Type} [Field K] [NumberField K]

def rowEdge (S : Finset V) (row : V → Finset (𝓞 K × 𝓞 K))
    (go : V → (𝓞 K × 𝓞 K) → V) (x y : V) (p q : 𝓞 K) : Prop :=
  x ∈ S ∧ (q,p) ∈ row x ∧ go x (q,p) = y

def orderRow (row : V → Finset (𝓞 K × 𝓞 K)) (b : ℕ) (x : V) :=
  clearPairs (row x) b.primeFactors b.primeFactors

def orderComponent (S : Finset V) (row : V → Finset (𝓞 K × 𝓞 K))
    (go : V → (𝓞 K × 𝓞 K) → V) (b : ℕ) (o : V) :=
  S.filter fun y => Relation.ReflTransGen (ColourMatrix.avoidsOrder (rowEdge S row go) b) o y

structure ComponentDegree (P : Finset (𝓞 K)) (S : Finset V)
    (row : V → Finset (𝓞 K × 𝓞 K)) (go : V → (𝓞 K × 𝓞 K) → V)
    (b : ℕ) (o : V) : Prop where
  root : o ∈ orderComponent S row go b o
  within : orderComponent S row go b o ⊆ S
  closed : ∀ x ∈ orderComponent S row go b o, ∀ e ∈ orderRow row b x,
    e.1 ∈ P ∧ e.2 ∈ P ∧ rationalBelow e.1 ≠ rationalBelow e.2 ∧
    (¬ rationalBelow e.1 ∣ b) ∧ (¬ rationalBelow e.2 ∣ b) ∧
    go x e ∈ orderComponent S row go b o
  loss : ∀ x ∈ orderComponent S row go b o, (row x).card ≤
    (orderRow row b x).card + 2 * Module.finrank ℚ K * b.primeFactors.card * P.card

theorem orderRow_spec (row : V → Finset (𝓞 K × 𝓞 K)) {b : ℕ} (hb : 0 < b)
    (x : V) (hp : ∀ e ∈ row x, Prime (Ideal.span {e.1}) ∧ Prime (Ideal.span {e.2}))
    (e : 𝓞 K × 𝓞 K) :
    e ∈ orderRow row b x ↔ e ∈ row x ∧ (¬ rationalBelow e.1 ∣ b) ∧ (¬ rationalBelow e.2 ∣ b) := by
  constructor
  · intro h
    obtain ⟨he,hq,hp'⟩ := Finset.mem_filter.mp h
    obtain ⟨hq₀,hp₀⟩ := hp e he
    exact ⟨he, fun h' => hq (Nat.mem_primeFactors.mpr ⟨(rationalBelow_spec hq₀).1,h',hb.ne'⟩),
      fun h' => hp' (Nat.mem_primeFactors.mpr ⟨(rationalBelow_spec hp₀).1,h',hb.ne'⟩)⟩
  · rintro ⟨he,hq,hp'⟩
    exact Finset.mem_filter.mpr ⟨he,fun h => hq (Nat.mem_primeFactors.mp h).2.1,
      fun h => hp' (Nat.mem_primeFactors.mp h).2.1⟩

theorem component_degree (P : Finset (𝓞 K)) (S : Finset V)
    (row : V → Finset (𝓞 K × 𝓞 K)) (go : V → (𝓞 K × 𝓞 K) → V)
    (hprime : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hinj : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hrow : ∀ x ∈ S, ∀ e ∈ row x, e.1 ∈ P ∧ e.2 ∈ P ∧
      rationalBelow e.1 ≠ rationalBelow e.2 ∧ go x e ∈ S)
    {b : ℕ} (hb : 0 < b) {o : V} (ho : o ∈ S) :
    ComponentDegree P S row go b o := by
  refine ⟨Finset.mem_filter.mpr ⟨ho,.refl⟩, Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx e he
    obtain ⟨hxS,hpath⟩ := Finset.mem_filter.mp hx
    have hp (a : 𝓞 K × 𝓞 K) (ha : a ∈ row x) :
        Prime (Ideal.span {a.1}) ∧ Prime (Ideal.span {a.2}) :=
      ⟨hprime _ (hrow x hxS a ha).1, hprime _ (hrow x hxS a ha).2.1⟩
    obtain ⟨he',hq,hp'⟩ := (orderRow_spec row hb x hp e).mp he
    obtain ⟨h₁,h₂,hne,hgo⟩ := hrow x hxS e he'
    exact ⟨h₁,h₂,hne,hq,hp',Finset.mem_filter.mpr
      ⟨hgo,hpath.tail ⟨e.2,e.1,⟨hxS,he',rfl⟩,hp',hq⟩⟩⟩
  · intro x hx
    have hs := (Finset.mem_filter.mp hx).1
    have h := clearPairs_card P hprime hinj (row x)
      (fun e he => ⟨(hrow x hs e he).1,(hrow x hs e he).2.1⟩)
      b.primeFactors b.primeFactors le_rfl le_rfl
    rw [show 2 * b.primeFactors.card * Module.finrank ℚ K * P.card =
      2 * Module.finrank ℚ K * b.primeFactors.card * P.card by ring] at h
    exact h

variable {P : Finset (𝓞 K)} {S : Finset V}
    {row : V → Finset (𝓞 K × 𝓞 K)} {go : V → (𝓞 K × 𝓞 K) → V}
    {b : ℕ} {o : V}

theorem order_factor_count (hb : 0 < b) : 2 ^ b.primeFactors.card ≤ b := by
  calc
    _ = ∏ _p ∈ b.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ b.primeFactors, p ^ b.factorization p := by
      apply Finset.prod_le_prod
      intro p hp
      obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hp
      have hk := hprime.factorization_pos_of_dvd hb.ne' hdvd
      exact hprime.two_le.trans (Nat.le_self_pow hk.ne' _)
    _ = b := (Nat.prod_primeFactors_pow_factorization hb.ne').symm

/-- The order divides the clearing determinant at the root. Its
polynomial bound costs only a logarithmic number of colours. -/
theorem order_factor_log (hb : 0 < b) {n : ℤ} (hn : n ≠ 0) (hd : b ∣ n.natAbs)
    {Y : ℝ} {D : ℕ} (hsize : (n.natAbs : ℝ) ≤ Y ^ D) :
    (b.primeFactors.card : ℝ) ≤ D * Real.log Y / Real.log 2 := by
  have hpow : (2 : ℝ) ^ b.primeFactors.card ≤ (n.natAbs : ℝ) := by
    exact_mod_cast (order_factor_count hb).trans (Nat.le_of_dvd (by omega) hd)
  have h := Real.log_le_log (by positivity) (hpow.trans hsize)
  rw [Real.log_pow, Real.log_pow] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr h

theorem order_log_budget (hb : 0 < b) {n : ℤ} (hn : n ≠ 0) (hd : b ∣ n.natAbs)
    {Y t N : ℝ} {D r : ℕ} (hN : 0 ≤ N) (hsize : (n.natAbs : ℝ) ≤ Y ^ D)
    (hc : 2 * (r : ℝ) * (D * Real.log Y / Real.log 2) * N ≤ t * N ^ 2 / 4) :
    2 * (r : ℝ) * b.primeFactors.card * N ≤ t * N ^ 2 / 4 := by
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (order_factor_log hb hn hd hsize) (by positivity)) hN) hc

theorem component_degree_floor (hc : ComponentDegree P S row go b o) {t : ℝ}
    (hdeg : ∀ x ∈ S, t * (P.card : ℝ) ^ 2 / 2 ≤ ((row x).card : ℝ))
    (hcost : 2 * (Module.finrank ℚ K : ℝ) * b.primeFactors.card * P.card ≤ t * (P.card : ℝ) ^ 2 / 4) :
    ∀ x ∈ orderComponent S row go b o,
      t * (P.card : ℝ) ^ 2 / 4 ≤ ((orderRow row b x).card : ℝ) := by
  intro x hx
  have h : ((row x).card : ℝ) ≤ ((orderRow row b x).card : ℝ) +
      2 * (Module.finrank ℚ K : ℝ) * b.primeFactors.card * P.card := by
    exact_mod_cast hc.loss x hx
  linarith only [h,hcost,hdeg x (hc.within hx)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ}

/-- Select the root by maximizing the additive order before deleting
colours. In row notation the first operator acts on u x. -/
theorem maximal_component_rows (hA : ColourMatrix A d) (P : Finset (𝓞 K)) (S : Finset V)
    (row : V → Finset (𝓞 K × 𝓞 K)) (go : V → (𝓞 K × 𝓞 K) → V)
    (hprime : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hinj : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hrow : ∀ x ∈ S, ∀ e ∈ row x, e.1 ∈ P ∧ e.2 ∈ P ∧
      rationalBelow e.1 ≠ rationalBelow e.2 ∧ go x e ∈ S)
    (hne : S.Nonempty) (u : V → ι → ℝ) (n : V → ℤ) (hn : ∀ x ∈ S, n x ≠ 0)
    (hu : ∀ x ∈ S, ColourMatrix.IntegralOver (n x) (u x))
    (hedge : ∀ x ∈ S, ∀ e ∈ row x, ∃ z, ColourMatrix.applyReal (A e.1) (u x) -
      ColourMatrix.applyReal (A e.2) (u (go x e)) = ColourMatrix.column z) :
    ∃ o ∈ S, ∃ b : ℕ, 0 < b ∧ b ∣ (n o).natAbs ∧
      (∀ y ∈ S, addOrderOf (ColourMatrix.residue (u y)) ≤ b) ∧
      ComponentDegree P S row go b o ∧
      ∀ y ∈ orderComponent S row go b o, addOrderOf (ColourMatrix.residue (u y)) = b := by
  have hend (x y : V) (p q : 𝓞 K) (he : rowEdge S row go x y p q) : y ∈ S := by
    obtain ⟨hx,hm,rfl⟩ := he
    exact (hrow x hx _ hm).2.2.2
  have hpq (x y : V) (p q : 𝓞 K) (he : rowEdge S row go x y p q) :
      Prime (Ideal.span {p}) ∧ Prime (Ideal.span {q}) := by
    have h := hrow x he.1 (q,p) he.2.1
    exact ⟨hprime _ h.2.1,hprime _ h.1⟩
  have he' (x y : V) (p q : 𝓞 K) (he : rowEdge S row go x y p q) :
      ∃ z, ColourMatrix.applyReal (A q) (u x) -
        ColourMatrix.applyReal (A p) (u y) = ColourMatrix.column z := by
    obtain ⟨hx,hm,rfl⟩ := he
    exact hedge x hx (q,p) hm
  obtain ⟨o,ho,b,hb,hdiv,hmax,hall⟩ :=
    hA.terminal_component (rowEdge S row go) S hne u n hn hu hend hpq he'
  refine ⟨o,ho,b,hb,hdiv,hmax,component_degree P S row go hprime hinj hrow hb ho,?_⟩
  intro y hy
  have h := (hall y (Finset.mem_filter.mp hy).2).2
  exact Nat.dvd_antisymm ((ColourMatrix.denominator_minimal b (u y)).mp ((h b).mpr (dvd_refl _)))
    ((h _).mp ((ColourMatrix.denominator_minimal _ (u y)).mpr (dvd_refl _)))

variable {I : Finset (𝓞 K)}

def orderEdges (G : Finset ((↥I × ↥P) × (↥I × ↥P))) (b : ℕ) :=
  G.filter fun e => (¬ rationalBelow e.1.2.val ∣ b) ∧ (¬ rationalBelow e.2.2.val ∣ b)

omit [NumberField K] in
theorem orderEdges_symmetric {G : Finset ((↥I × ↥P) × (↥I × ↥P))} (b : ℕ)
    (hs : ∀ a c, (a,c) ∈ G → (c,a) ∈ G) :
    ∀ a c, (a,c) ∈ orderEdges G b → (c,a) ∈ orderEdges G b := by
  intro a c he
  obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hs a c h,h₂,h₁⟩

/-- Exactly the surviving row is realized by the filtered subgraph on
the component. Both inclusions preserve the original pair of labels. -/
theorem orderRow_eq_primeRow (G : Finset ((↥I × ↥P) × (↥I × ↥P))) (B : Finset (𝓞 K))
    {o : 𝓞 K} (hc : ComponentDegree P B (primeRow G B) (primeGo G B) b o)
    {x : 𝓞 K} (hx : x ∈ orderComponent B (primeRow G B) (primeGo G B) b o) :
    orderRow (primeRow G B) b x =
      primeRow (orderEdges G b) (orderComponent B (primeRow G B) (primeGo G B) b o) x := by
  let D := orderComponent B (primeRow G B) (primeGo G B) b o
  let z : ↥I × ↥P → 𝓞 K := fun a => a.1.val
  let p : ↥I × ↥P → 𝓞 K := fun a => a.2.val
  ext e
  constructor
  · intro he
    obtain ⟨_,_,_,hq,hp,hy⟩ := hc.closed x hx e he
    have hmem : e ∈ primeRow G B x := (Finset.mem_filter.mp he).1
    obtain ⟨a,c,hg,_,_,ha,heq,ht⟩ := walkRow_edge G z p B x e hmem
    subst e
    have hax : z a ∈ D := by rw [ha]; exact hx
    have hcy : z c ∈ D := by rw [ht]; exact hy
    have hkeep : (a,c) ∈ orderEdges G b := Finset.mem_filter.mpr ⟨hg,hq,hp⟩
    exact Finset.mem_image.mpr ⟨(a,c),Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hkeep,hax,hcy⟩,ha⟩,rfl⟩
  · intro he
    obtain ⟨a,c,hg,ha,hc',hx',heq,_⟩ := walkRow_edge (orderEdges G b) z p D x e he
    subst e
    obtain ⟨hag,hq,hp⟩ := Finset.mem_filter.mp hg
    have hmem : (p a,p c) ∈ primeRow G B x :=
      Finset.mem_image.mpr ⟨(a,c),Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hag,hc.within ha,hc.within hc'⟩,hx'⟩,rfl⟩
    exact Finset.mem_filter.mpr ⟨hmem,fun h => hq (Nat.mem_primeFactors.mp h).2.1,
      fun h => hp (Nat.mem_primeFactors.mp h).2.1⟩

/-- Degree in the actual induced subgraph, in the normalization used
by the expansion estimate. -/
theorem prime_component_degree (G : Finset ((↥I × ↥P) × (↥I × ↥P))) (B : Finset (𝓞 K))
    {o : 𝓞 K} (hc : ComponentDegree P B (primeRow G B) (primeGo G B) b o)
    {t : ℝ} (hdeg : ∀ x ∈ B, t * (P.card : ℝ) ^ 2 / 2 ≤ ((primeRow G B x).card : ℝ))
    (hcost : 2 * (Module.finrank ℚ K : ℝ) * b.primeFactors.card * P.card ≤ t * (P.card : ℝ) ^ 2 / 4) :
    ∀ x ∈ orderComponent B (primeRow G B) (primeGo G B) b o,
      t * (P.card : ℝ) ^ 2 / 4 ≤ ((outgoing (orderEdges G b) (fun a => a.1.val)
        (orderComponent B (primeRow G B) (primeGo G B) b o) x).card : ℝ) := by
  intro x hx
  have hh := component_degree_floor hc hdeg hcost x hx
  rw [orderRow_eq_primeRow G B hc hx] at hh
  exact hh.trans (Nat.cast_le.mpr Finset.card_image_le)

variable {X : Type} [Fintype X]

theorem prime_maximal_component (hA : ColourMatrix A d) (v : ↥I × ↥P → X → ℂ) (m : X → 𝓞 K)
    {Q h r τ : ℝ} {H : ℕ} (hr : 0 < r) (hgap : 4 * Q * h < r * H)
    (hsep : SeparatedCentres I H) (hprime : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P)
    (hp : ∀ q ∈ P, ∀ φ : K →+* ℂ, ‖φ (q : K)‖ ≤ Q)
    (hl : ∀ q ∈ P, ∀ φ : K →+* ℂ, r ≤ ‖φ (q : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((a.2.val * m x : 𝓞 K) : K) - φ (a.1.val : K)‖ ≤ h)
    (G : Finset ((↥I × ↥P) × (↥I × ↥P))) (hG : G ⊆ primeEdges v τ)
    (B : Finset (𝓞 K)) (hne : B.Nonempty) {t : ℝ}
    (hdeg : ∀ x ∈ B, t * (P.card : ℝ) ^ 2 / 2 ≤
      ((outgoing G (fun a => a.1.val) B x).card : ℝ))
    (u : 𝓞 K → ι → ℝ) (n : 𝓞 K → ℤ) (hn : ∀ x ∈ B, n x ≠ 0)
    (hu : ∀ x ∈ B, ColourMatrix.IntegralOver (n x) (u x))
    (hedge : ∀ a c, (a,c) ∈ G → a.1.val ∈ B → c.1.val ∈ B →
      ∃ z, ColourMatrix.applyReal (A a.2.val) (u a.1.val) -
        ColourMatrix.applyReal (A c.2.val) (u c.1.val) = ColourMatrix.column z) :
    ∃ o ∈ B, ∃ b : ℕ, 0 < b ∧ b ∣ (n o).natAbs ∧
      (∀ y ∈ B, addOrderOf (ColourMatrix.residue (u y)) ≤ b) ∧
      ComponentDegree P B (primeRow G B) (primeGo G B) b o ∧
      (∀ y ∈ orderComponent B (primeRow G B) (primeGo G B) b o,
        addOrderOf (ColourMatrix.residue (u y)) = b) ∧
      (2 * (Module.finrank ℚ K : ℝ) * b.primeFactors.card * P.card ≤ t * (P.card : ℝ) ^ 2 / 4 →
        ∀ x ∈ orderComponent B (primeRow G B) (primeGo G B) b o,
          t * (P.card : ℝ) ^ 2 / 4 ≤ ((outgoing (orderEdges G b) (fun a => a.1.val)
            (orderComponent B (primeRow G B) (primeGo G B) b o) x).card : ℝ)) := by
  obtain ⟨hcard,hrow⟩ := prime_walk_rows v m hr hgap hsep hp hl hs G hG B
  have he (x : 𝓞 K) (_ : x ∈ B) (e : 𝓞 K × 𝓞 K) (he : e ∈ primeRow G B x) :
      ∃ z, ColourMatrix.applyReal (A e.1) (u x) -
        ColourMatrix.applyReal (A e.2) (u (primeGo G B x e)) = ColourMatrix.column z :=
    walkRow_transfer G (fun a => a.1.val) (fun a => a.2.val) B
      (fun x e y => ∃ z, ColourMatrix.applyReal (A e.1) (u x) -
        ColourMatrix.applyReal (A e.2) (u y) = ColourMatrix.column z) hedge x e he
  obtain ⟨o,ho,b,hb,hdiv,hmax,hc,hord⟩ := maximal_component_rows hA P B
    (primeRow G B) (primeGo G B) hprime hinj hrow hne u n hn hu he
  refine ⟨o,ho,b,hb,hdiv,hmax,hc,hord,fun hcost => prime_component_degree G B hc ?_ hcost⟩
  intro x hx
  rw [hcard x]
  exact hdeg x hx

end SarnakK.Overlap
