module

public import SarnakK.PlaneKBracketEmbed
public import SarnakK.PlaneKBracketPatch
public import SarnakK.PlaneKSandersFixed

/-!
# Quantitative bracket linearization from high additive energy
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

def graphRank (k : ℕ) := 2^40*(cleanBits 6 k)^5 + 1

def graphCost (k : ℕ) := cleanBits 6 k + cellCost (graphRank k)

theorem cellCost_mono {p q : ℕ} (h : p ≤ q) : cellCost p ≤ cellCost q := by
  unfold cellCost
  gcongr

variable [NeZero M] {A : Finset ℤ}

theorem cyclic_patch (hm : 2*N ≤ M) (ha : inWindow N A) {f : ℤ → Target d}
    (he : M^3 ≤ 2^k * (lifted M A f).addEnergy (lifted M A f)) :
    ∃ H ⊆ A, M ≤ 2^graphCost k * H.card ∧ ∃ r ≤ graphRank k,
      ∃ (l : Fin r → ℤ) (L : V r →ₗ[ℝ] V d) (b : V d),
        ∀ x ∈ H, f x = phases d (L (coordinates M l x) + b) := by
  have hM := NeZero.pos M
  have hs := (Finset.card_le_univ (residues M A)).trans_eq (ZMod.card M)
  obtain ⟨B,hB,hb,hf⟩ := freiman (f ∘ ZMod.valMinAbs) (vector_separates d)
    (by decide : 0 < 6) hM hs he
  have h₀ : 1 ≤ cleanBits 6 k := by unfold cleanBits; omega
  have hd : (Fintype.card (ZMod M):ℝ) ≤ 2^cleanBits 6 k * B.card := by
    rw [ZMod.card]
    exact_mod_cast hb
  obtain ⟨S,hS,hq⟩ := quasi_bogolyubov_fixed h₀ hd
  obtain ⟨r,hr,⟨C⟩⟩ := Lattice.cyclic_chart S
  have hr' : r ≤ graphRank k := hr.trans (Nat.succ_le_succ hS)
  let X := B.image ZMod.valMinAbs
  have hX : X ⊆ A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp (hB hy)
    rwa [recover hm ha hx']
  have hx : X.card = B.card := Finset.card_image_of_injective _ ZMod.injective_valMinAbs
  have hn : X.Nonempty := Finset.card_pos.mp (hx.symm ▸ Nat.pos_of_mul_pos_left (hM.trans_le hb))
  have hcast (x : ℤ) (hx : x ∈ X) : (x:ZMod M) ∈ B := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rwa [ZMod.coe_valMinAbs]
  obtain ⟨H,hH,hh,l,L,b,h⟩ := linear_patch C hf hq hn hcast
  refine ⟨H,hH.trans hX,?_,r,hr',l,L,b,fun x ht => ?_⟩
  · rw [graphCost,pow_add,Nat.mul_assoc]
    refine hb.trans (Nat.mul_le_mul_left _ ?_)
    rw [← hx]
    exact hh.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (cellCost_mono hr')))
  simpa only [Function.comp_apply,recover hm ha (hX (hH ht))] using h x ht

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
