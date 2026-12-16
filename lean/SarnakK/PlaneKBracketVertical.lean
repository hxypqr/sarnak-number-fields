module

public import SarnakK.PlaneKBracketCut

/-!
# Finite vertical obstructions of a graph in a possibly infinite group
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}
variable [DecidableEq G] [DecidableEq F] (f : G → F) {A B : Finset G}

def graph (A : Finset G) : Finset (G × F) := A.image fun x => (x,f x)

def vertical (m : ℕ) (A : Finset G) : Finset F :=
  let D := m • graph f A - m • graph f A
  ((D.filter fun z => z.1 = 0).image Prod.snd).erase 0

theorem mem_vertical {v : F} :
    v ∈ vertical f m A ↔ v ≠ 0 ∧ (0,v) ∈ m • graph f A - m • graph f A := by
  rw [vertical,Finset.mem_erase,Finset.mem_image]
  constructor
  · rintro ⟨hv,⟨x,y⟩,h,rfl⟩
    obtain ⟨hh,hx⟩ := Finset.mem_filter.mp h
    change x = 0 at hx
    subst x
    exact ⟨hv,hh⟩
  rintro ⟨hv,h⟩
  exact ⟨hv,(0,v),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem vertical_mono (h : B ⊆ A) : vertical f m B ⊆ vertical f m A := by
  have hi : m • graph f B ⊆ m • graph f A :=
    Finset.nsmul_subset_nsmul_left (Finset.image_subset_image h)
  intro v hv
  rw [mem_vertical] at hv ⊢
  exact ⟨hv.1,Finset.sub_subset_sub hi hi hv.2⟩

theorem difference_cost (χ : Test F)
    (hc : ∀ x ∈ B, ∀ y ∈ B, ‖val (χ (f x))-val (χ (f y))‖ ≤ 1/(16*n:ℝ))
    {a b : G × F} (ha : a ∈ m • graph f B) (hb : b ∈ m • graph f B) :
    ‖val (χ a.2) - val (χ b.2)‖ ≤ m * (1/(16*n:ℝ)) := by
  induction m generalizing a b with
  | zero =>
    simp only [zero_nsmul,Finset.mem_zero] at ha hb
    simp [ha,hb]
  | succ m ih =>
    rw [succ_nsmul] at ha hb
    obtain ⟨a,ha',c,hc',rfl⟩ := Finset.mem_add.mp ha
    obtain ⟨b,hb',d,hd,rfl⟩ := Finset.mem_add.mp hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hd
    change ‖val (χ (a.2+f x))-val (χ (b.2+f y))‖ ≤ _
    rw [map_add,map_add,val_add,val_add,Nat.cast_succ,add_mul,one_mul]
    let z := val (χ b.2) * val (χ (f x))
    refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
    unfold z
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,val_norm,val_norm,mul_one,one_mul]
    exact add_le_add (ih ha' hb') (hc _ hx _ hy)

theorem vertical_near (hm : 0 < m) {χ : Test F}
    (hc : ∀ x ∈ B, ∀ y ∈ B, ‖val (χ (f x))-val (χ (f y))‖ ≤ 1/(16*m:ℝ))
    {v : F} (hv : v ∈ vertical f m B) : near χ v := by
  obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_sub.mp ((mem_vertical f).mp hv).2
  have hh := difference_cost f χ hc ha hb
  have he' : a.2 = v + b.2 := sub_eq_iff_eq_add.mp (congrArg Prod.snd he)
  rw [he',map_add,val_dist,show (m:ℝ)*(1/(16*m:ℝ)) = 1/16 by field_simp] at hh
  exact hh

theorem prune (hs : Separates F) (hm : 0 < m) {V : Finset ℂ} (hv : CircleCover (8*m) V)
    (A : Finset G) :
    ∃ B ⊆ A, A.card ≤ V.card * B.card ∧ 3*(vertical f m B).card ≤ 2*(vertical f m A).card := by
  obtain ⟨χ,hχ⟩ := halve hs (vertical f m A) fun _ h => ((mem_vertical f).mp h).1
  obtain ⟨B,hB,hb,hc⟩ := cluster hv A f χ
  have hh : vertical f m B ⊆ (vertical f m A).filter (near χ) := fun _ h =>
    Finset.mem_filter.mpr ⟨vertical_mono f hB h,vertical_near f hm hc h⟩
  exact ⟨B,hB,hb,by have := Finset.card_le_card hh; omega⟩

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
