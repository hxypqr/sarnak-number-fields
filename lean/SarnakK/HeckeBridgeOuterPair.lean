module

public import SarnakK.HeckeBridgeKernel

/-!
# Multiplication of the two outer factors in a noncommutative transport
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
variable {G H D : Type} [Group G] [Group H]

/-- A pair acts on the middle path by multiplication on both sides.
Right factors accumulate in reverse order. -/
structure Pair (G : Type) where
  left : G
  right : G

namespace Pair

variable (p q : Pair G) (x : G)

def modify := p.left⁻¹ * x * p.right⁻¹

def combine : Pair G := ⟨p.left * q.left,q.right * p.right⟩

def error (L : G →* G) : Pair G := ⟨(L p.left)⁻¹ * q.left, q.right * (L p.right)⁻¹⟩

theorem reconstruct : p.left * p.modify x * p.right = x := by
  unfold modify
  group

theorem combine_modify : (p.combine q).modify x = q.modify (p.modify x) := by
  simp only [modify,combine,mul_inv_rev]
  group

theorem combine_error (u : Pair G) (L : G →* G) :
    (p.combine q).error u L = q.error (p.error u L) L := by
  simp only [error,combine,map_mul,mul_inv_rev,mul_assoc]

theorem error_decomposition (L : G →* G) :
    (p.error q L).modify (L (p.modify x)) = q.modify (L x) := by
  simp only [modify,error,map_mul,map_inv]
  group

theorem error_left (L : G →* G) :
    (p.error q L).left⁻¹ = q.left⁻¹ * L p.left := by simp [error]

theorem error_right (L : G →* G) :
    (p.error q L).right = q.right * (L p.right)⁻¹ := rfl

end Pair
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
