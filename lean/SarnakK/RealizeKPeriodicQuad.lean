module

public import SarnakK.RealizeKPeriodicIsotropic

/-!
# Horizontal relations for a fourfold product

An alternating product of tests comes with the corresponding signed
sum of their forms. Expressing its isotropy in four separate blocks
makes the dependence on each individual frequency tuple explicit.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}
  {χ : Fin r → AddChar G ℂ} {ρ : ℝ}

def QuadRespects (χ₁ χ₂ χ₃ χ₄ : Fin r → AddChar G ℂ) (D : ℝ) (v₁ v₂ v₃ v₄ : V r) : Prop :=
  ∀ a b c e : Fin r → ℤ,
    (∀ i, |(a i:ℝ)| ≤ D) → (∀ i, |(b i:ℝ)| ≤ D) →
    (∀ i, |(c i:ℝ)| ≤ D) → (∀ i, |(e i:ℝ)| ≤ D) →
    atChar χ₁ a + atChar χ₂ b + (atChar χ₃ c + atChar χ₄ e) = 0 →
    pairInt v₁ a + pairInt v₂ b + (pairInt v₃ c + pairInt v₄ e) = 0

def QuadIsotropic (χ₁ χ₂ χ₃ χ₄ : Fin r → AddChar G ℂ) (Ω : Form r) (D : ℝ) : Prop :=
  ∀ v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄,
    QuadRespects χ₁ χ₂ χ₃ χ₄ D v₁ v₂ v₃ v₄ →
    QuadRespects χ₁ χ₂ χ₃ χ₄ D w₁ w₂ w₃ w₄ →
    Ω v₁ w₁ - Ω v₂ w₂ - (Ω v₃ w₃ - Ω v₄ w₄) = 0

variable {r s : ℕ}

def fstLin (r s : ℕ) : V (r+s) →ₗ[ℝ] V r where
  toFun v i := v (Fin.castAdd s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sndLin (r s : ℕ) : V (r+s) →ₗ[ℝ] V s where
  toFun v i := v (Fin.natAdd r i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def minus (Ω : Form r) (Γ : Form s) : Form (r+s) :=
  (Ω.comp (fstLin r s)).compl₂ (fstLin r s) - (Γ.comp (sndLin r s)).compl₂ (sndLin r s)

theorem minus_apply (Ω : Form r) (Γ : Form s) (v w : V (r+s)) :
    minus Ω Γ v w = Ω (fstLin r s v) (fstLin r s w) - Γ (sndLin r s v) (sndLin r s w) :=
  rfl

theorem fst_append (v : V r) (w : V s) : fstLin r s (Fin.append v w) = v := by
  ext i
  exact Fin.append_left ..

theorem snd_append (v : V r) (w : V s) : sndLin r s (Fin.append v w) = w := by
  ext i
  exact Fin.append_right ..

omit [Fintype G] in
theorem atChar_append (χ : Fin r → AddChar G ℂ) (ψ : Fin s → AddChar G ℂ)
    (m : Fin (r+s) → ℤ) :
    atChar (Fin.append χ ψ) m =
      atChar χ (m ∘ Fin.castAdd s) + atChar ψ (m ∘ Fin.natAdd r) := by
  rw [atChar,Fin.sum_univ_add]
  simp only [atChar,Function.comp_apply,Fin.append_left,Fin.append_right]

theorem pairInt_append (v : V r) (w : V s) (m : Fin (r+s) → ℤ) :
    pairInt (Fin.append v w) m = pairInt v (m ∘ Fin.castAdd s) + pairInt w (m ∘ Fin.natAdd r) := by
  rw [pairInt,Fin.sum_univ_add]
  simp only [pairInt,Function.comp_apply,Fin.append_left,Fin.append_right]

variable {χ₁ χ₂ χ₃ χ₄ : Fin r → AddChar G ℂ} {Ω : Form r} {D : ℝ}

omit [Fintype G] in
theorem QuadRespects.combined {v₁ v₂ v₃ v₄ : V r}
    (h : QuadRespects χ₁ χ₂ χ₃ χ₄ D v₁ v₂ v₃ v₄) :
    Respects (Fin.append (Fin.append χ₁ χ₂) (Fin.append χ₃ χ₄)) D
      (Fin.append (Fin.append v₁ v₂) (Fin.append v₃ v₄)) := by
  intro m hm he
  rw [atChar_append,atChar_append,atChar_append] at he
  rw [pairInt_append,pairInt_append,pairInt_append]
  exact h _ _ _ _ (fun _ => hm _) (fun _ => hm _) (fun _ => hm _) (fun _ => hm _) he

omit [Fintype G] in
theorem Isotropic.quad
    (h : Isotropic (Fin.append (Fin.append χ₁ χ₂) (Fin.append χ₃ χ₄))
      (minus (minus Ω Ω) (minus Ω Ω)) D) :
    QuadIsotropic χ₁ χ₂ χ₃ χ₄ Ω D := by
  intro v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄ hv hw
  simpa only [minus_apply,fst_append,snd_append] using h _ _ hv.combined hw.combined

end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
