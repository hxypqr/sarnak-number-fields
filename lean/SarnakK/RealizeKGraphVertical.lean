module

public import SarnakK.RealizeKGraphCut

/-!
# Vertical differences of finite frequency graphs

A set of input points clustered at one character evaluation only
contributes small evaluations to bounded iterated difference sets.
Taking a cluster removes a fixed fraction of the nonzero vertical
differences, at the cost of a fixed fraction of the input set.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G]
  {m : ℕ} {V : Finset ℂ} (ψ : G → AddChar G ℂ)

def frequencyGraph (A : Finset G) := A.image fun x => (x,ψ x)

def vertical (m : ℕ) (A : Finset G) : Finset (AddChar G ℂ) :=
  Finset.univ.filter fun χ => χ ≠ 0 ∧ (0,χ) ∈ m • frequencyGraph ψ A - m • frequencyGraph ψ A

@[simp] theorem mem_vertical {A : Finset G} {χ : AddChar G ℂ} :
    χ ∈ vertical ψ m A ↔ χ ≠ 0 ∧ (0,χ) ∈ m • frequencyGraph ψ A - m • frequencyGraph ψ A := by
  simp [vertical]

theorem vertical_mono {A B : Finset G} (hs : B ⊆ A) :
    vertical ψ m B ⊆ vertical ψ m A := by
  have hg : frequencyGraph ψ B ⊆ frequencyGraph ψ A := Finset.image_subset_image hs
  have hp : m • frequencyGraph ψ B ⊆ m • frequencyGraph ψ A := Finset.nsmul_subset_nsmul_left hg
  intro χ h
  rw [mem_vertical] at h ⊢
  exact ⟨h.1,Finset.sub_subset_sub hp hp h.2⟩

theorem difference_evaluation {B : Finset G} {z : G} {ε : ℝ}
    (hc : ∀ x ∈ B, ∀ y ∈ B, ‖ψ x z - ψ y z‖ ≤ ε)
    (u v : G × AddChar G ℂ) (hu : u ∈ m • frequencyGraph ψ B) (hv : v ∈ m • frequencyGraph ψ B) :
    ‖u.2 z - v.2 z‖ ≤ m * ε := by
  induction m generalizing u v with
  | zero =>
    simp only [zero_nsmul,Finset.mem_zero] at hu hv
    simp [hu,hv]
  | succ m ih =>
    rw [succ_nsmul] at hu hv
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨c,hc',d,hd,rfl⟩ := Finset.mem_add.mp hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hd
    change ‖(a.2 + ψ x) z - (c.2 + ψ y) z‖ ≤ _
    rw [AddChar.add_apply,AddChar.add_apply,Nat.cast_succ,add_mul,one_mul]
    have he : a.2 z * ψ x z - c.2 z * ψ y z =
        (a.2 z - c.2 z) * ψ x z + c.2 z * (ψ x z - ψ y z) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,AddChar.norm_apply,AddChar.norm_apply,mul_one,one_mul]
    exact add_le_add (ih a c ha hc') (hc x hx y hy)

theorem vertical_cluster {B : Finset G} {z : G} (hm : 0 < m)
    (hc : ∀ x ∈ B, ∀ y ∈ B, ‖ψ x z - ψ y z‖ ≤ 1/(2*m:ℝ))
    (χ : AddChar G ℂ) (hχ : χ ∈ vertical ψ m B) :
    (1:ℝ)/2 ≤ (χ z).re := by
  obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_sub.mp ((mem_vertical ψ).mp hχ).2
  have hs := difference_evaluation ψ hc a b ha hb
  rw [show (m:ℝ)*(1/(2*m:ℝ)) = 1/2 by field_simp] at hs
  have he' : a.2 = χ + b.2 := by
    exact sub_eq_iff_eq_add.mp (congrArg Prod.snd he)
  rw [he',AddChar.add_apply,← sub_one_mul,norm_mul,AddChar.norm_apply,mul_one] at hs
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans hs)).1
  rw [Complex.sub_re,Complex.one_re] at hr
  linarith

theorem decrease_vertical (hm : 0 < m) (hv : CircleCover m V) (A : Finset G) :
    ∃ B ⊆ A, A.card ≤ V.card * B.card ∧ 3 * (vertical ψ m B).card ≤
      2 * (vertical ψ m A).card := by
  obtain ⟨z,hz⟩ := character_cut (vertical ψ m A) fun _ h => ((mem_vertical ψ).mp h).1
  obtain ⟨B,hs,hb,hc⟩ := hv.cluster A ψ z
  refine ⟨B,hs,hb,le_trans (Nat.mul_le_mul_left 3 (Finset.card_le_card ?_)) hz⟩
  intro χ hχ
  exact Finset.mem_filter.mpr ⟨vertical_mono ψ hs hχ,vertical_cluster ψ hm hc χ hχ⟩

end SarnakK.Hecke.CoordinateInverse.Derivative
