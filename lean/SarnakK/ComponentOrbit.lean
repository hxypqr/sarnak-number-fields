module

public import SarnakK.ResidueOrbit
public import SarnakK.ComponentDegree

/-!
# Retaining the degree and quotient equation on the same labelled graph

A deterministic row recovers the actual endpoint of each retained edge.
We restrict both endpoints before asking for a Fourier comparison, so
the quotient labelling is never used outside its own component.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open SarnakK.ColourMatrix SarnakK.OrbitOrders
open scoped Classical NumberField

variable {K ι : Type} [Field K] [NumberField K] {I P : Finset (𝓞 K)}
    {G : Finset ((↥I × ↥P) × (↥I × ↥P))} {B : Finset (𝓞 K)}

omit [NumberField K] in
theorem prime_row_edge (hc : ∀ x, (primeRow G B x).card =
    (outgoing G (fun a => a.1.val) B x).card)
    (x y : ↥I) (p q : ↥P) (he : ((x,q),(y,p)) ∈ G) (hx : x.val ∈ B) (hy : y.val ∈ B) :
    rowEdge B (primeRow G B) (primeGo G B) x.val y.val p.val q.val := by
  let z : ↥I × ↥P → 𝓞 K := fun a => a.1.val
  let l : ↥I × ↥P → 𝓞 K := fun a => a.2.val
  have ho : ((x,q),(y,p)) ∈ outgoing G z B x.val :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,hx,hy⟩,rfl⟩
  have hr : (q.val,p.val) ∈ primeRow G B x.val := Finset.mem_image.mpr ⟨_,ho,rfl⟩
  have hi : Set.InjOn (fun e : (↥I × ↥P) × (↥I × ↥P) => (l e.1,l e.2)) ↑(outgoing G z B x.val) :=
    Finset.card_image_iff.mp (hc x.val)
  obtain ⟨a,c,hac,ha,hc',haz,hl,hgo⟩ := walkRow_edge G z l B x.val _ hr
  have ho' : (a,c) ∈ outgoing G z B x.val :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hac,ha,hc'⟩,haz⟩
  have hpair : (a,c) = ((x,q),(y,p)) := hi ho' ho hl
  exact ⟨hx,hr,hgo.symm.trans (congrArg (fun e => z e.2) hpair)⟩

def componentEdges (G : Finset ((↥I × ↥P) × (↥I × ↥P))) (b : ℕ) (S : Finset (𝓞 K)) :=
  induced (orderEdges G b) (fun a => a.1.val) S

omit [NumberField K] in
theorem component_outgoing (b : ℕ) (S : Finset (𝓞 K)) (x : 𝓞 K) :
    outgoing (componentEdges G b S) (fun a => a.1.val) S x =
      outgoing (orderEdges G b) (fun a => a.1.val) S x := by
  ext e
  simp only [outgoing,componentEdges,induced,Finset.mem_filter]
  tauto

variable [Fintype ι] [DecidableEq ι] {A : 𝓞 K → Matrix ι ι ℤ} {d b : ℕ}

/-- All the arithmetic constraints consumed by the quotient comparison
hold for the same S, the same b and the actual edges of the component. -/
theorem component_orbit (hA : ColourMatrix A d) (hd : 0 < d) (hpoly : PolynomialEntries A)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hcard : ∀ x, (primeRow G B x).card = (outgoing G (fun a => a.1.val) B x).card)
    (hrow : ∀ x ∈ B, ∀ e ∈ primeRow G B x, e.1 ∈ P ∧ e.2 ∈ P ∧
      rationalBelow e.1 ≠ rationalBelow e.2 ∧ primeGo G B x e ∈ B)
    {o : 𝓞 K} (hb : 0 < b) (hc : ComponentDegree P B (primeRow G B) (primeGo G B) b o)
    (u : 𝓞 K → ι → ℝ)
    (hord : ∀ y ∈ orderComponent B (primeRow G B) (primeGo G B) b o,
      addOrderOf (residue (u y)) = b)
    (hedge : ∀ x ∈ B, ∀ e ∈ primeRow G B x, ∃ z,
      applyReal (A e.1) (u x) - applyReal (A e.2) (u (primeGo G B x e)) = column z)
    {t : ℝ} (hdeg : ∀ x ∈ B, t * (P.card : ℝ) ^ 2 / 2 ≤ ((primeRow G B x).card : ℝ))
    (hcost : 2 * (Module.finrank ℚ K : ℝ) * b.primeFactors.card * P.card ≤ t * (P.card : ℝ) ^ 2 / 4) :
    ∃ S ⊆ B, S.Nonempty ∧
      (∀ x ∈ S, t / 4 * (P.card : ℝ) ^ 2 ≤
        ((outgoing (componentEdges G b S) (fun a => a.1.val) S x).card : ℝ)) ∧
      ∃ H : Subgroup (labelRing K b)ˣ, b ≤ loss d * Nat.card ((labelRing K b)ˣ ⧸ H) ^ 2 ∧
        ∃ ξ : ↥I → (labelRing K b)ˣ ⧸ H, ∀ x y p q, ((x,q),(y,p)) ∈ componentEdges G b S →
          QuotientGroup.mk' H (labelUnit b q.val) * ξ x =
          QuotientGroup.mk' H (labelUnit b p.val) * ξ y := by
  let R := rowEdge B (primeRow G B) (primeGo G B)
  let S := orderComponent B (primeRow G B) (primeGo G B) b o
  have hpq (x y p q) (he : R x y p q) : Prime (Ideal.span {p}) ∧ Prime (Ideal.span {q}) := by
    have h := hrow x he.1 (q,p) he.2.1
    exact ⟨hp _ h.2.1,hp _ h.1⟩
  have he (x y p q) (e : R x y p q) :
      ∃ z, applyReal (A q) (u x) - applyReal (A p) (u y) = column z := by
    obtain ⟨hx,hpq',rfl⟩ := e
    exact hedge x hx (q,p) hpq'
  have hcomp (y) (hy : Relation.ReflTransGen (avoidsOrder R b) o y) :
      ∀ m : ℕ, ColourMatrix.IntegralOver (m : ℤ) (u y) ↔ b ∣ m := by
    have hyB : y ∈ B := by
      induction hy with
      | refl => exact hc.within hc.root
      | tail _ h _ =>
        obtain ⟨p,q,⟨hx,hm,rfl⟩,_⟩ := h
        exact (hrow _ hx (q,p) hm).2.2.2
    intro m
    rw [denominator_minimal, hord y (Finset.mem_filter.mpr ⟨hyB,hy⟩)]
  obtain ⟨H,hH,ξ,hξ⟩ := residue_orbit hA hd hb hpoly R o u hpq he hcomp
  refine ⟨S,hc.within,⟨o,hc.root⟩,?_,H,hH,fun x => ξ x.val,?_⟩
  · intro x hx
    rw [component_outgoing, show t / 4 * (P.card : ℝ) ^ 2 = t * (P.card : ℝ) ^ 2 / 4 by ring]
    exact prime_component_degree G B hc hdeg hcost x hx
  · intro x y p q he'
    obtain ⟨he₀,hx,hy⟩ := Finset.mem_filter.mp he'
    obtain ⟨hG,hq,hp'⟩ := Finset.mem_filter.mp he₀
    exact hξ _ _ _ _ (Finset.mem_filter.mp hx).2
      (prime_row_edge hcard x y p q hG (hc.within hx) (hc.within hy)) hp' hq

end SarnakK.Overlap
