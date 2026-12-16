module

public import SarnakK.PlaneKBSG
public import SarnakK.RealizeKDerivativeGraph

/-!
# The parallelogram count as an ordinary additive energy
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Finset
open scoped Classical BigOperators _root_.Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] (ψ : G → AddChar G ℂ) (H : Set G)

def vertex (x : G) := (x,ψ x)
def graph := (Finset.univ.filter fun x => x ∈ H).image (vertex ψ)
def blocks := Finset.univ.filter fun t : G × G × G => compatible ψ H t.1 t.2.1 t.2.2

theorem vertex_mem {x : G} (hx : x ∈ H) : vertex ψ x ∈ graph ψ H :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)

theorem graph_size : (graph ψ H).card ≤ Fintype.card G :=
  card_image_le.trans ((card_filter_le _ _).trans_eq (card_univ))

theorem energy_count :
    graphEnergy ψ H * (Fintype.card G:ℝ)^3 = (blocks ψ H).card := by
  unfold graphEnergy blocks
  rw [← Finset.sum_boole,← univ_product_univ,sum_product]
  simp only [← univ_product_univ,sum_product,Fintype.expect_eq_sum_div_card,
    ← Finset.sum_div]
  have hh : (Fintype.card G:ℝ) ≠ 0 := by positivity
  field_simp

theorem blocks_le :
    (blocks ψ H).card ≤ (graph ψ H).addEnergy (graph ψ H) := by
  let v := vertex ψ
  let f (t : G × G × G) :=
    ((v (t.2.2+t.2.1+t.1),v (t.2.2+t.2.1)),v t.2.2,v (t.2.2+t.1))
  unfold addEnergy
  apply card_le_card_of_injOn f
  · rintro ⟨d,k,x⟩ h
    obtain ⟨_,hx,hd,hk,hkd,he⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨vertex_mem ψ H hkd,vertex_mem ψ H hk⟩,mem_product.mpr
      ⟨vertex_mem ψ H hx,vertex_mem ψ H hd⟩⟩,Prod.ext ?_ he⟩
    change x+k+d+x = x+k+(x+d)
    abel
  rintro ⟨d,k,x⟩ _ ⟨d',k',x'⟩ _ h
  have hx : x = x' := congrArg (fun a => a.2.1.1) h
  have hk : x+k = x'+k' := congrArg (fun a => a.1.2.1) h
  have hd : x+d = x'+d' := congrArg (fun a => a.2.2.1) h
  subst x'
  rw [add_left_cancel hk,add_left_cancel hd]

theorem energy_graph_le :
    graphEnergy ψ H * (Fintype.card G:ℝ)^3 ≤ ((graph ψ H).addEnergy (graph ψ H):ℝ) := by
  rw [energy_count]
  exact Nat.cast_le.mpr (blocks_le ψ H)

end SarnakK.Hecke.CoordinateInverse.Derivative
