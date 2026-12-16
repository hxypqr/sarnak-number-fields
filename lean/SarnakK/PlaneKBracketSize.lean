module

public import SarnakK.PlaneKBracketVertical

/-!
# Polynomial cost of removing every vertical obstruction

Plünnecke–Ruzsa bounds the number of disjoint vertical translates of
a graph. Repeated binary cuts then force projection injectivity on
the required iterated sumset.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}
variable [DecidableEq G] [DecidableEq F] (f : G → F) {A B : Finset G}

omit [AddCommGroup G] [AddCommGroup F] in
theorem graph_card (A : Finset G) : (graph f A).card = A.card :=
  Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

theorem translates (A : Finset G) :
    (vertical f m A).card * A.card ≤ ((m+1) • graph f A - m • graph f A).card := by
  let ι (p : F × G) : G × F := (0,p.1) + (p.2,f p.2)
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn ι
  · rintro ⟨v,x⟩ hp
    obtain ⟨hv,hx⟩ := Finset.mem_product.mp hp
    obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_sub.mp ((mem_vertical f).mp hv).2
    rw [succ_nsmul]
    refine Finset.mem_sub.mpr ⟨a+(x,f x),Finset.add_mem_add ha
      (Finset.mem_image.mpr ⟨x,hx,rfl⟩),b,hb,?_⟩
    change _ = (0,v) + (x,f x)
    rw [← he]
    abel
  rintro ⟨v,x⟩ _ ⟨w,y⟩ _ he
  have hxy : x = y := by simpa [ι] using congrArg Prod.fst he
  subst y
  have hw : v = w := add_right_cancel (show v + f x = w + f x from congrArg Prod.snd he)
  rw [hw]

theorem vertical_size (ha : A.Nonempty) (m : ℕ) :
    ((vertical f m A).card:ℝ) ≤ ((graph f A + graph f A).card / (A.card:ℝ))^(m+1+m) := by
  have hA := Finset.card_pos.mpr ha
  have hg : (graph f A).Nonempty := ha.image _
  have hp := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hg (graph f A) (m+1) m
  rw [graph_card,div_pow,div_mul_eq_mul_div] at hp
  have hq := (le_div_iff₀ (by positivity)).mp hp
  have hn : ((m+1) • graph f A - m • graph f A).card * A.card^(m+1+m) ≤
      (graph f A + graph f A).card^(m+1+m) * A.card := by exact_mod_cast hq
  rw [div_pow,le_div_iff₀ (by positivity)]
  have he := (Nat.mul_le_mul_right _ (translates (m := m) f A)).trans hn
  rw [mul_right_comm] at he
  exact_mod_cast (Nat.le_of_mul_le_mul_right he hA)

theorem clean (hs : Separates F) (hm : 0 < m) {V : Finset ℂ} (hv : CircleCover (8*m) V)
    (A : Finset G) :
    ∃ B ⊆ A, A.card ≤ ((vertical f m A).card+1)^(6*V.card) * B.card ∧
      vertical f m B = ∅ := by
  by_cases he : vertical f m A = ∅
  · exact ⟨A,Finset.Subset.refl _,by simp [he],he⟩
  have hn := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  obtain ⟨B,hB,hb,hc⟩ := prune f hs hm hv A
  obtain ⟨C,hsub,hc',he'⟩ := clean hs hm hv B
  refine ⟨C,hsub.trans hB,hb.trans ((Nat.mul_le_mul_left _ hc').trans ?_),he'⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (cut_price hn hc V.card)
termination_by (vertical f m A).card
decreasing_by omega

def Freiman (m : ℕ) (A : Finset G) : Prop :=
  Set.InjOn Prod.fst (↑(m • graph f A) : Set (G × F))

theorem freiman_of_clean (h : vertical f m A = ∅) : Freiman f m A := by
  intro a ha b hb he
  refine Prod.ext he ?_
  by_contra hn
  have he' : (0,a.2-b.2) = a-b := Prod.ext (sub_eq_zero.mpr he).symm rfl
  have hm : a.2-b.2 ∈ vertical f m A :=
    (mem_vertical f).mpr ⟨sub_ne_zero.mpr hn,he'.symm ▸ Finset.sub_mem_sub ha hb⟩
  simp [h] at hm

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
