module

public import SarnakK.PlaneKSunAnchor
public import SarnakK.PlaneKSunColor

/-!
# A common family of first entries with two independent anchors
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
namespace Sun

variable {G : Type} [AddCommGroup G] [Fintype G] {k d n : ℕ}

variable {Q R : Finset (Tuple G)}

def additive (t : Tuple G) : Prop := t.1+t.2.2.2 = t.2.1+t.2.2.1

omit [Fintype G] in
theorem inj23 {s t : Tuple G} (hs : additive s) (ht : additive t)
    (he : s.1 = t.1) (hp : (s.2.1,s.2.2.1) = (t.2.1,t.2.2.1)) : s = t := by
  obtain ⟨a,b,c,d⟩ := s
  obtain ⟨x,y,z,w⟩ := t
  simp only [additive,Prod.mk.injEq] at *
  obtain ⟨rfl,rfl⟩ := hp
  subst x
  rw [add_left_cancel (hs.trans ht.symm)]
  simp

omit [Fintype G] in
theorem inj24 {s t : Tuple G} (hs : additive s) (ht : additive t)
    (he : s.1 = t.1) (hp : (s.2.1,s.2.2.2) = (t.2.1,t.2.2.2)) : s = t := by
  obtain ⟨a,b,c,d⟩ := s
  obtain ⟨x,y,z,w⟩ := t
  simp only [additive,Prod.mk.injEq] at *
  obtain ⟨rfl,rfl⟩ := hp
  subst x
  rw [add_left_cancel (hs.symm.trans ht)]
  simp

theorem many.square (h : many Q n)
    (hh : Q.card^2 ≤ Fintype.card G * (Fintype.card (G × G) * R.card)) : many R (2*n) := by
  rw [Fintype.card_prod,← mul_assoc,← sq,← pow_succ'] at hh
  unfold many
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card G)^3)
  rw [← sq]
  refine (Nat.pow_le_pow_left h 2).trans ?_
  rw [mul_pow,← pow_mul,Nat.mul_comm n]
  exact (Nat.mul_le_mul_left _ hh).trans_eq (mul_left_comm ..)

theorem first_count (h : many Q n) (ha : ∀ t ∈ Q, additive t) :
    Fintype.card G ≤ 2^n * (Q.image Prod.fst).card := by
  have he : Q.card ≤ ((Q.image Prod.fst) ×ˢ (Finset.univ : Finset (G × G))).card := by
    apply Finset.card_le_card_of_injOn (fun t => (t.1,t.2.1,t.2.2.1))
    · exact fun _ ht => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_univ _⟩
    exact fun _ ht _ hu hh => inj23 (ha _ ht) (ha _ hu)
      (Prod.mk.inj hh).1 (Prod.mk.inj hh).2
  rw [Finset.card_product,Finset.card_univ,Fintype.card_prod,← sq] at he
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card G)^2)
  rw [← pow_succ',mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ he)

theorem two_anchors (h : many Q n) (ha : ∀ t ∈ Q, additive t) :
    ∃ R ⊆ Q, many R (4*n) ∧ ∃ a b c e : G, ∀ x ∈ R.image Prod.fst,
      (∃ y, (x,a,b,y) ∈ Q) ∧ (∃ y, (x,c,y,e) ∈ Q) := by
  obtain ⟨⟨a,b⟩,B,hB,hb,h₁⟩ := anchor Q Prod.fst (fun t => (t.2.1,t.2.2.1))
    (fun _ ht _ hu => inj23 (ha _ ht) (ha _ hu))
  obtain ⟨⟨c,e⟩,R,hR,hr,h₂⟩ := anchor B Prod.fst (fun t => (t.2.1,t.2.2.2))
    (fun _ ht _ hu => inj24 (ha _ (hB ht)) (ha _ (hB hu)))
  refine ⟨R,hR.trans hB,by rw [show 4*n = 2*(2*n) by omega]; exact (h.square hb).square hr,
    a,b,c,e,fun x hx => ?_⟩
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨x,y,z,w⟩,hq,he,hp⟩ := h₁ t (hR ht)
  obtain ⟨⟨x',y',z',w'⟩,hq',he',hp'⟩ := h₂ t ht
  simp only [Prod.mk.injEq] at he he' hp hp'
  obtain ⟨rfl,rfl⟩ := hp
  obtain ⟨rfl,rfl⟩ := hp'
  exact ⟨⟨w,he ▸ hq⟩,⟨z',he' ▸ hB hq'⟩⟩

end Sun
end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
