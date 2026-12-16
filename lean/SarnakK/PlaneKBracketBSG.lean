module

public import SarnakK.PlaneKBracketSize
public import SarnakK.PlaneKBSGGraph

/-!
# A graph with many additive quadruples has a large Freiman restriction

All costs are binary exponents. For fixed order the density loss is
polynomial in the reciprocal of the normalized energy.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}
variable [DecidableEq G] [DecidableEq F] (f : G → F) {A B : Finset G}

omit [AddCommGroup G] [AddCommGroup F] in
theorem subgraph {X : Finset (G × F)} (h : X ⊆ graph f A) :
    ∃ B ⊆ A, graph f B = X := by
  have hp (x) (hx : x ∈ X) : x.1 ∈ A ∧ (x.1,f x.1) = x := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (h hx)
    exact ⟨hy,rfl⟩
  refine ⟨X.image Prod.fst,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact (hp _ hx).1
  rw [graph,Finset.image_image]
  exact (Finset.image_congr (g := id) (fun x hx => (hp x hx).2)).trans Finset.image_id

theorem bsg (hn : 0 < N) (ha : A.card ≤ N)
    (he : N^3 ≤ 2^k * (graph f A).addEnergy (graph f A)) :
    ∃ B ⊆ A, N ≤ 2^(k+3) * B.card ∧ (graph f B + graph f B).card ≤ 2^(45+19*k) * N := by
  have hA : ((graph f A).card:ℝ) ≤ N := by rw [graph_card]; exact_mod_cast ha
  have h : ((2:ℝ)^k)⁻¹ * N^3 ≤ ((graph f A).addEnergy (graph f A):ℝ) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast he
  obtain ⟨X,hX,hx,_,hs⟩ := extract_with hA (by positivity) (by positivity) h
  obtain ⟨B,hB,rfl⟩ := subgraph f hX
  rw [graph_card] at hx
  refine ⟨B,hB,?_,?_⟩
  · have h' : (N:ℝ) ≤ 2^(k+3)*(B.card:ℝ) := by
      rw [pow_add,mul_assoc]
      rw [div_le_iff₀ (by norm_num),inv_mul_le_iff₀ (by positivity)] at hx
      simpa only [show (2:ℝ)^3 = 8 by norm_num,mul_comm (8:ℝ)] using hx
    exact_mod_cast h'
  rw [inv_pow,div_inv_eq_mul,← pow_mul,Nat.mul_comm k,← pow_add] at hs
  exact_mod_cast hs

def cleanBits (m k : ℕ) := k+3 + ((48+20*k)*(m+1+m)+1)*coverPrice (8*m)

theorem freiman (hs : Separates F) (hm : 0 < m) (hn : 0 < N) (ha : A.card ≤ N)
    (he : N^3 ≤ 2^k * (graph f A).addEnergy (graph f A)) :
    ∃ B ⊆ A, N ≤ 2^cleanBits m k * B.card ∧ Freiman f m B := by
  obtain ⟨C,hC,hc,hx⟩ := bsg f hn ha he
  have hc' : 0 < C.card := Nat.pos_of_mul_pos_left (hn.trans_le hc)
  have hr : (graph f C + graph f C).card ≤ 2^(48+20*k) * C.card := by
    refine hx.trans ((Nat.mul_le_mul_left _ hc).trans ?_)
    rw [← mul_assoc,← pow_add,show 45+19*k+(k+3) = 48+20*k by omega]
  have hd : ((graph f C + graph f C).card:ℝ) / C.card ≤ 2^(48+20*k) :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hr)
  have hv : (vertical f m C).card ≤ 2^((48+20*k)*(m+1+m)) := by
    have hh := (vertical_size f (Finset.card_pos.mp hc') m).trans
      (pow_le_pow_left₀ (by positivity) hd _)
    rw [← pow_mul] at hh
    exact_mod_cast hh
  have hv' : (vertical f m C).card+1 ≤ 2^((48+20*k)*(m+1+m)+1) := by
    rw [pow_succ]
    have hp : 0 < 2^((48+20*k)*(m+1+m)) := by positivity
    omega
  have hp : 0 < 8*m := by positivity
  obtain ⟨B,hB,hb,hb'⟩ := clean f hs hm (circle_cover hp).choose_spec C
  refine ⟨B,hB.trans hC,hc.trans ?_,freiman_of_clean f hb'⟩
  conv_rhs => rw [cleanBits,coverPrice,dite_eq_left hp,pow_add,Nat.mul_assoc,pow_mul]
  exact Nat.mul_le_mul_left _ (hb.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv' _)))

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
