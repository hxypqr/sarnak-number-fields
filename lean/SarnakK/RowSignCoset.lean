module

public import SarnakK.RowSignCube

/-!
# Fubini along the fibers of an additive quotient
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

variable {G R : Type} [AddCommGroup G] [AddCommGroup R]

/-- Split a finite abelian group into the base of the quotient and
a copy of the kernel. The section need not be additive. -/
def cosetEquiv (φ : G →+ R) (b : R → G) (hb : ∀ r, φ (b r) = r) :
    (R × ↥φ.ker) ≃ G where
  toFun z := b z.1 + z.2.val
  invFun x := (φ x, ⟨x - b (φ x),by
    rw [AddMonoidHom.mem_ker,map_sub,hb,sub_self]⟩)
  left_inv := by
    rintro ⟨r,h⟩
    have he := AddMonoidHom.mem_ker.mp h.property
    apply Prod.ext
    · simp only [map_add,hb,he,add_zero]
    · apply Subtype.ext
      simp only [map_add,hb,he,add_zero,add_sub_cancel_left]
  right_inv := by
    intro x
    exact add_sub_cancel _ _

variable [Fintype G] [Fintype R]

theorem subgroupCube_coset (φ : G →+ R) (b : R → G) (hb : ∀ r, φ (b r) = r)
    (s : ℕ) (f : G → ℂ) :
    subgroupCube (List.replicate s φ.ker) f =
      𝔼 r, subgroupCube (List.replicate s ⊤) (fun x : ↥φ.ker => f (b r + x.val)) := by
  induction s generalizing f with
  | zero =>
    simp only [List.replicate_zero,subgroupCube,Complex.re_expect]
    rw [← Fintype.expect_equiv (cosetEquiv φ b hb)
      (fun z => (f (b z.1 + z.2.val)).re) _ (fun _ => rfl),
      ← Finset.univ_product_univ,Finset.expect_product]
  | succ s ih =>
    rw [List.replicate_succ,List.replicate_succ,subgroupCube]
    simp only [ih,subgroupCube_top]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun r _ => Finset.expect_congr rfl fun h _ => ?_
    apply congrArg (subgroupCube _)
    funext x
    simp only [multiplicativeDiff,AddSubgroup.coe_add,add_assoc]

theorem subgroupCube_coset_power (φ : G →+ R) (b : R → G) (hb : ∀ r, φ (b r) = r)
    (n : ℕ) (f : G → ℂ) :
    subgroupCube (List.replicate (n+1) φ.ker) f =
      𝔼 r, gowersPower n (fun x : ↥φ.ker => f (b r + x.val)) := by
  rw [subgroupCube_coset φ b hb]
  simp only [subgroupCube_full]

end SarnakK
