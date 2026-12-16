module

public import SarnakK.PlaneKSunBasis

/-!
# A bounded system of rows encoding the short horizontal relations
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice
namespace Sun

variable {G : Type} [AddCommGroup G] [Fintype G] {k d n : ℕ}

abbrev Tuple (G : Type) := G × G × G × G
abbrev System (d : ℕ) := Fin (4*d) → Rows d

def image (p : G → V d) (t : Tuple G) : Directions d :=
  ((p t.1,p t.2.1),p t.2.2.1,p t.2.2.2)

def short (k : ℕ) (a : Row d) : Prop := ∀ i, |(a i:ℝ)| ≤ 2^k

def bounded (k : ℕ) (a : Rows d) : Prop :=
  short k a.1.1 ∧ short k a.1.2 ∧ short k a.2.1 ∧ short k a.2.2

def vanishes (χ : G → Fin d → AddChar G ℂ) (t : Tuple G) (a : Rows d) : Prop :=
  atChar (χ t.1) a.1.1 + atChar (χ t.2.1) a.1.2 +
    (atChar (χ t.2.2.1) a.2.1 + atChar (χ t.2.2.2) a.2.2) = 0

def kernel (u : System d) (v₁ v₂ v₃ v₄ : V d) : Prop :=
  ∀ i, linearRow (u i) ((v₁,v₂),v₃,v₄) = 0

def compatible (χ : G → Fin d → AddChar G ℂ) (t : Tuple G) (k : ℕ) (u : System d) : Prop :=
  (∀ i, bounded k (u i)) ∧ (∀ i, vanishes χ t (u i)) ∧
    ∀ v₁ v₂ v₃ v₄, kernel u v₁ v₂ v₃ v₄ →
      QuadRespects (χ t.1) (χ t.2.1) (χ t.2.2.1) (χ t.2.2.2) (2^k) v₁ v₂ v₃ v₄

def isotropic (Ω : Form d) (u : System d) : Prop :=
  ∀ v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄,
    kernel u v₁ v₂ v₃ v₄ → kernel u w₁ w₂ w₃ w₄ →
      Ω v₁ w₁ - Ω v₂ w₂ - (Ω v₃ w₃ - Ω v₄ w₄) = 0

variable {χ : G → Fin d → AddChar G ℂ} {Ω : Form d} {z : G} {t : Tuple G}
  {u : System d} {c : Fin (4*d) → ℤ}

omit [Fintype G] in
theorem choose_system (χ : G → Fin d → AddChar G ℂ) (t : Tuple G) (k : ℕ) :
    ∃ u : System d, compatible χ t k u := by
  let p (a : Rows d) := bounded k a ∧ vanishes χ t a
  have h₀ : p 0 := by simp [p,bounded,short,vanishes,atChar]
  obtain ⟨u,hu,he⟩ := compress linearRow p h₀ (dimension d).le
  refine ⟨u,fun i => (hu i).1,fun i => (hu i).2,?_⟩
  intro v₁ v₂ v₃ v₄ hv a b c e ha hb hc he' hz
  exact he _ hv ((a,b),c,e) ⟨⟨ha,hb,hc,he'⟩,hz⟩

omit [Fintype G] in
theorem compatible.isotropic (h : compatible χ t k u)
    (hi : QuadIsotropic (χ t.1) (χ t.2.1) (χ t.2.2.1) (χ t.2.2.2) Ω (2^k)) :
    isotropic Ω u :=
  fun _ _ _ _ _ _ _ _ hv hw => hi _ _ _ _ _ _ _ _
    (h.2.2 _ _ _ _ hv) (h.2.2 _ _ _ _ hw)

theorem pair_bound {a : Row d} (ha : short k a) (χ : Fin d → AddChar G ℂ) (z : G) :
    |pairInt (logs χ z) a| ≤ d * (2:ℝ)^k := by
  rw [pairInt]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hs (i : Fin d) : |logs χ z i * (a i:ℝ)| ≤ 2^k := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((angle_bound _ _).trans
      (by norm_num))).trans (ha i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)

def carry (χ : G → Fin d → AddChar G ℂ) (z : G) (t : Tuple G)
    (u : System d) (c : Fin (4*d) → ℤ) : Prop :=
  ∀ i, linearRow (u i) (image (fun x => logs (χ x) z) t) = c i

theorem choose_carry (h : compatible χ t k u) (z : G) :
    ∃ c : Fin (4*d) → ℤ, carry χ z t u c := by
  have hv (i) : Torus.phase (linearRow (u i) (image (fun x => logs (χ x) z) t)) =
      Torus.phase 0 := by
    have he := congrArg (fun ψ : AddChar G ℂ => ψ z) (h.2.1 i)
    simp only [AddChar.add_apply,atChar_apply,AddChar.zero_apply] at he
    change Torus.phase (_ + _ + (_ + _)) = _
    rw [Torus.phase_add,Torus.phase_add,Torus.phase_add]
    exact he.trans (by simp [Torus.phase])
  choose c hc using fun i => phase_equal (hv i)
  exact ⟨c,fun i => (hc i).trans (zero_add _)⟩

end Sun
end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
