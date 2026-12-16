module

public import SarnakK.SignBridgeLiftWalks

/-!
# An upper bound for walks outside large middle clusters
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

omit [Fintype V] [Fintype P] in
theorem fibre_count {α β : Type} [Fintype α] (A : Finset α) (B : Finset β)
    (f : α → β) (hf : ∀ x ∈ A, f x ∈ B) {r : ℝ}
    (h : ∀ y ∈ B, ((A.filter fun x => f x = y).card:ℝ) ≤ r) :
    (A.card:ℝ) ≤ B.card*r := by
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn
    (fun x => (f x,x)) ?_ ?_)) (real_flags_le h)
  · intro x hx
    exact mem_flags.mpr ⟨hf x hx,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  exact fun _ _ _ _ he => (Prod.mk.inj he).2

def large (R : ℕ → Point V P → Point V P → Prop) (u : ℝ) (a : Point V P) : Prop :=
  ∃ S : Finset (Point V P), a ∈ S ∧ Clique (R 0) S ∧ u ≤ (S.card:ℝ)

def seeds (R : ℕ → Point V P → Point V P → Prop) (u : ℝ) (U : Finset V) (c : P) :=
  U.filter fun x => large R u (x,c)

def cold (G : Graph V P) (χ : P → ℕ) (R : ℕ → Point V P → Point V P → Prop)
    (u : ℝ) (U : Finset V) :=
  (walks G χ U).filter fun a => ¬large R u a.1.1

variable {u : ℝ} {U : Finset V}

theorem Frame.endpoints (h : Frame G χ R L W k J) {e f : Arrow V P}
    (hw : (e,f) ∈ walks G χ U) : L e.2 f.2 := by
  obtain ⟨he,hf,heq,_,_⟩ := walks_spec hw
  have h₁ : R 0 e.1 e.2 := h.edge _ _ (mem_switched.mp he)
  have h₂ : R 0 f.1 f.2 := h.edge _ _ (mem_switched.mp hf)
  rw [← heq] at h₂
  exact h.close _ _ _ _ (h.final (by decide) (h.sym 0 (by decide) _ _ h₁))
    (h.final (by decide) h₂) (h.final (by decide) (h.refl _))

theorem Frame.cold_fibre (h : Frame G χ R L W k J)
    (f : Point V P → Point V P → Point V P → Fin J)
    (hf : ∀ a b : Point V P, χ a.2 ≠ χ b.2 → ∀ x y, joinsPoint G a x → joinsPoint G b x →
      joinsPoint G a y → joinsPoint G b y → f a b x = f a b y → R 0 x y)
    (hu : 0 ≤ u) (j : Point V P × Point V P × Fin J) :
    (((cold G χ R u U).filter fun w =>
      (w.1.2,w.2.2,f w.1.2 w.2.2 w.1.1) = j).card:ℝ) ≤ u := by
  rcases j with ⟨a,b,j⟩
  let A := (cold G χ R u U).filter fun w =>
    (w.1.2,w.2.2,f w.1.2 w.2.2 w.1.1) = (a,b,j)
  let π (w : Arrow V P × Arrow V P) := w.1.1
  have key (w) (hw : w ∈ A) : w = ((π w,a),(π w,b)) ∧
      joinsPoint G a (π w) ∧ joinsPoint G b (π w) ∧ χ a.2 ≠ χ b.2 ∧
      f a b (π w) = j ∧ ¬large R u (π w) := by
    rcases w with ⟨⟨x,a'⟩,y,b'⟩
    obtain ⟨hmem,he⟩ := Finset.mem_filter.mp hw
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,hj⟩ := he
    obtain ⟨hwalk,hn⟩ := Finset.mem_filter.mp hmem
    obtain ⟨h₁,h₂,heq,_,hχ⟩ := walks_spec hwalk
    change x = y at heq
    subst y
    exact ⟨rfl,h.toSimple.symmetric _ _ (mem_switched.mp h₁),
      h.toSimple.symmetric _ _ (mem_switched.mp h₂),hχ,hj,hn⟩
  by_cases he : A.Nonempty
  · obtain ⟨w,hw⟩ := he
    have hi : Set.InjOn π ↑A := by
      intro x hx y hy he
      exact (key x hx).1.trans ((congrArg (fun z => ((z,a),(z,b))) he).trans (key y hy).1.symm)
    have hc : Clique (R 0) (A.image π) := by
      intro x hx y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨_,h₁,h₂,hχ,h₃,_⟩ := key z hz
      obtain ⟨_,h₄,h₅,_,h₆,_⟩ := key p hp
      exact hf a b hχ _ _ h₁ h₂ h₄ h₅ (h₃.trans h₆.symm)
    change (A.card:ℝ) ≤ u
    rw [← Finset.card_image_iff.mpr hi]
    exact le_of_not_ge fun hs => (key w hw).2.2.2.2.2
      ⟨A.image π,Finset.mem_image_of_mem π hw,hc,hs⟩
  change (A.card:ℝ) ≤ u
  simpa [Finset.not_nonempty_iff_eq_empty.mp he] using hu

end SarnakK.SimLift
