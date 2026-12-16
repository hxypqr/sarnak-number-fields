module

public import SarnakK.RealizeKGraphPrune
public import SarnakK.RealizeKGraphSize
public import SarnakK.PlaneKBSGGraph

/-!
# Freiman restrictions of arbitrary fixed order

The small doubling graph from Balog–Szemerédi–Gowers can be thinned at
polynomial cost until projection to its base is injective on all sums
of the prescribed length. No primality condition on the group order
is required.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G] {m : ℕ} {δ : ℝ}
  (ψ : G → AddChar G ℂ)

def coverPrice (m : ℕ) : ℕ :=
  if h : 0 < m then 6 * (circle_cover h).choose.card else 0

def freimanDensity (m : ℕ) (δ : ℝ) : ℝ :=
  (δ/8) / (((2^45/δ^19)/(δ/8))^(m+1+m)+1)^coverPrice m

theorem freimanDensity_pos (m : ℕ) (hδ : 0 < δ) : 0 < freimanDensity m δ := by
  unfold freimanDensity
  positivity

def FreimanOn (m : ℕ) (B : Finset G) : Prop :=
  Set.InjOn Prod.fst (↑(m • frequencyGraph ψ B) : Set (G × AddChar G ℂ))

theorem freiman_of_vertical {B : Finset G} (he : vertical ψ m B = ∅) :
    FreimanOn ψ m B := by
  intro a ha b hb h
  apply Prod.ext h
  by_contra hne
  have he' : (0,a.2-b.2) = a-b := Prod.ext (sub_eq_zero.mpr h).symm rfl
  have hm : a.2-b.2 ∈ vertical ψ m B :=
    (mem_vertical ψ).mpr ⟨sub_ne_zero.mpr hne,he'.symm ▸ Finset.sub_mem_sub ha hb⟩
  simp [he] at hm

theorem freiman_graph {H : Set G} (hm : 0 < m) (hδ : 0 < δ)
    (he : δ ≤ graphEnergy ψ H) :
    ∃ B : Finset G, (∀ x ∈ B, x ∈ H) ∧ freimanDensity m δ * Fintype.card G ≤ (B.card:ℝ) ∧
      FreimanOn ψ m B := by
  obtain ⟨A,hA,ha,_,hs⟩ := small_graph ψ hδ he
  have hα : 0 < δ/8 := by positivity
  have hβ : 0 < (Fintype.card G:ℝ) := by positivity
  rw [mul_div_right_comm] at ha
  have ha' : 0 < (A.card:ℝ) := (mul_pos hα hβ).trans_le ha
  have hn : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast ha')
  have hr : (frequencyGraph ψ A + frequencyGraph ψ A).card / (A.card:ℝ) ≤ (2^45/δ^19)/(δ/8) := by
    refine (div_le_iff₀ ha').mpr (hs.trans ?_)
    exact (show (2^45/δ^19)*Fintype.card G =
      (2^45/δ^19)/(δ/8)*(δ/8*Fintype.card G) by field_simp).trans_le
        (mul_le_mul_of_nonneg_left ha (by positivity))
  have hv := (vertical_size ψ hn m).trans (pow_le_pow_left₀ (by positivity) hr _)
  obtain ⟨B,hB,hb,hv'⟩ := remove_vertical ψ hm (circle_cover hm).choose_spec A
  refine ⟨B,fun x hx => hA x (hB hx),?_,freiman_of_vertical ψ hv'⟩
  rw [freimanDensity,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (B.card:ℝ)]
  refine ha.trans (le_trans (b := ((vertical ψ m A).card+1:ℝ)^coverPrice m * (B.card:ℝ)) ?_ ?_)
  · rw [coverPrice,dite_eq_left hm]
    exact_mod_cast hb
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_left hv _) _) (by positivity)

end SarnakK.Hecke.CoordinateInverse.Derivative
