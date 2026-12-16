module

public import SarnakK.RealizeKGraphVertical

/-!
# Bounding the number of vertical differences by small doubling

Translating a graph by distinct vertical characters gives disjoint
copies. Plünnecke–Ruzsa on their union controls the number of copies
by a fixed power of the doubling constant.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators Pointwise NNRat
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G] {m : ℕ}
  (ψ : G → AddChar G ℂ)

omit [Fintype G] in
theorem graph_card (A : Finset G) : (frequencyGraph ψ A).card = A.card :=
  Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

theorem translates (A : Finset G) :
    (vertical ψ m A).card * A.card ≤
      ((m+1) • frequencyGraph ψ A - m • frequencyGraph ψ A).card := by
  let i (p : AddChar G ℂ × G) : G × AddChar G ℂ := (0,p.1) + (p.2,ψ p.2)
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn i
  · rintro ⟨χ,x⟩ hp
    obtain ⟨hχ,hx⟩ := Finset.mem_product.mp hp
    obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_sub.mp ((mem_vertical ψ).mp hχ).2
    rw [succ_nsmul]
    refine Finset.mem_sub.mpr ⟨a+(x,ψ x),Finset.add_mem_add ha
      (Finset.mem_image.mpr ⟨x,hx,rfl⟩),b,hb,?_⟩
    change _ = (0,χ) + (x,ψ x)
    rw [← he]
    abel
  rintro ⟨χ,x⟩ _ ⟨θ,y⟩ _ he
  have hxy : x = y := by simpa [i] using congrArg Prod.fst he
  subst y
  have hc : χ = θ := add_right_cancel (show χ + ψ x = θ + ψ x from congrArg Prod.snd he)
  rw [hc]

theorem vertical_size {A : Finset G} (ha : A.Nonempty) (m : ℕ) :
    ((vertical ψ m A).card:ℝ) ≤
      ((frequencyGraph ψ A + frequencyGraph ψ A).card / (A.card:ℝ))^(m+1+m) := by
  have hA := Finset.card_pos.mpr ha
  have hg : (frequencyGraph ψ A).Nonempty := ha.image _
  have hp := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hg (frequencyGraph ψ A) (m+1) m
  rw [graph_card,div_pow,div_mul_eq_mul_div] at hp
  have hq := (le_div_iff₀ (by positivity)).mp hp
  have hn : ((m+1) • frequencyGraph ψ A - m • frequencyGraph ψ A).card * A.card^(m+1+m) ≤
      (frequencyGraph ψ A + frequencyGraph ψ A).card^(m+1+m) * A.card := by exact_mod_cast hq
  rw [div_pow,le_div_iff₀ (by positivity)]
  have he := (Nat.mul_le_mul_right _ (translates (m := m) ψ A)).trans hn
  rw [mul_right_comm] at he
  exact_mod_cast (Nat.le_of_mul_le_mul_right he hA)

end SarnakK.Hecke.CoordinateInverse.Derivative
