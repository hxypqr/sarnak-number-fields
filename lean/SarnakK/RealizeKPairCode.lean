module

public import SarnakK.RealizeKPairGraph

/-!
# A polynomial-size menu for the edge automorphism

The height cutoff and menu size have exponents independent of D.
The formula for the two original paths has a smooth factor on the
left and a rational factor on the right.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev Matrix GraphLie
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D B b : ℕ} {h : NilSize M s D}
    {j : Fin p.dim} {J : Subgroup (M.G × M.G)}

def graphPower (r b : ℕ) := 1 + b * (r+r+1) * (r+1)

def menuPower (r b : ℕ) := (1 + graphPower r b) * (1+r*r)

theorem graph_bound (r b : ℕ) (hd : (r+1) * r.factorial ≤ D) :
    graphBound r (D^b) ≤ D^graphPower r b := by
  unfold graphBound heightCost graphPower
  rw [pow_add  D 1,pow_one,pow_mul D _ (r+1),pow_mul D b]
  exact Nat.mul_le_mul_right _ hd

theorem menu_bound (r b : ℕ) (hd : 3 ≤ D) :
    Fintype.card (GraphCode (Fin r) (D^graphPower r b)) ≤ D^menuPower r b := by
  have he : Fintype.card (GraphCode (Fin r) (D^graphPower r b)) =
      (2*D^graphPower r b+1)^(1+r*r) := by
    simp only [GraphCode,Entry,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      pow_add,pow_one,pow_mul]
  rw [he,menuPower,pow_mul D _ (1+r*r)]
  apply Nat.pow_le_pow_left
  rw [pow_add D 1,pow_one]
  have hone : 1 ≤ D^graphPower r b := Nat.one_le_pow _ _ (by omega)
  exact (show 2 * D^graphPower r b + 1 ≤ 3 * D^graphPower r b by omega).trans
    (Nat.mul_le_mul_right _ hd)

theorem RationalPlane.code (hp : RationalPlane h J (D^b)) (hd : 1 ≤ D)
    (hm : (p.dim+1) * p.dim.factorial ≤ D) (hj : ∀ i, i ≤ j)
    (hs : SingleCenter M j) (hl : OntoLeft J) (hr : OntoRight J) (hf : Free M j J) :
    ∃ (c : GraphCode (Fin p.dim) (D^graphPower p.dim b)) (φ : M.G ≃* M.G),
      (∀ x y, (x,y) ∈ J ↔ φ y = x) ∧ Implements h φ (decode c) ∧
      (∃ Q, HasHeight Q (D^graphPower p.dim b) ∧ Implements h φ.symm Q) := by
  obtain ⟨φ,hφ,⟨P,⟨q,hq,hq',A,hA,he⟩,hP⟩,Q,⟨r,hr,hr',C,hC,hC'⟩,hQ⟩ :=
    hp.graph (Nat.one_le_pow _ _ hd) hj hs hl hr hf
  have hh := graph_bound p.dim b hm
  have hheight : HasHeight P (D^graphPower p.dim b) :=
    ⟨q,hq,hq'.trans hh,A,fun i k => (hA i k).trans hh,he⟩
  obtain ⟨c,hc⟩ := hheight.code
  refine ⟨c,φ,hφ,by rwa [hc],Q,⟨r,hr,hr'.trans hh,C,fun i k => (hC i k).trans hh,hC'⟩,hQ⟩

theorem graph_identity {G : Type} [Group G] {H : Subgroup (G × G)}
    {φ : G ≃* G} (hφ : ∀ x y, (x,y) ∈ H ↔ φ y = x)
    {g ε f γ : G × G} (hf : f ∈ H) (he : g = ε * f * γ) :
    g.1 = ε.1 * φ ε.2⁻¹ * φ g.2 * (φ γ.2⁻¹ * γ.1) := by
  have h := (hφ f.1 f.2).mp hf
  rw [he]
  simp only [Prod.fst_mul,Prod.snd_mul,map_mul,map_inv,h]
  group

end SarnakK.PrimeTransfer.MarkWave.NilPair
