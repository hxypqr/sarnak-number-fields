module

public import SarnakK.PlaneKProductCoordinates
public import SarnakK.PlaneKProductRename

/-!
# Products of filtered rational tables of the same complexity
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Table.Joint
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r t s D : ℕ} (A : Table r s D) (B : Table t s D)

def mulPoly (i : Fin (r+t)) :=
  Sum.elim (fun j => rename (duplicate (left A B)) (A.law.mulPoly j))
    (fun j => rename (duplicate (right A B)) (B.law.mulPoly j)) (order A B i)

def invPoly (i : Fin (r+t)) :=
  Sum.elim (fun j => rename (left A B) (A.law.invPoly j))
    (fun j => rename (right A B) (B.law.invPoly j)) (order A B i)

theorem mul_left (j : Fin r) :
    mulPoly A B (left A B j) = rename (duplicate (left A B)) (A.law.mulPoly j) := by
  simp [mulPoly,left]

theorem mul_right (j : Fin t) :
    mulPoly A B (right A B j) = rename (duplicate (right A B)) (B.law.mulPoly j) := by
  simp [mulPoly,right]

theorem inv_left (j : Fin r) :
    invPoly A B (left A B j) = rename (left A B) (A.law.invPoly j) := by
  simp [invPoly,left]

theorem inv_right (j : Fin t) :
    invPoly A B (right A B j) = rename (right A B) (B.law.invPoly j) := by
  simp [invPoly,right]

def law : GradedGroup (A.G × B.G) (r+t) where
  coord := coord A B
  weight := weight A B
  positive i := by
    rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [wt_left]; exact A.law.positive _
    rw [wt_right]; exact B.law.positive _
  mulPoly := mulPoly A B
  invPoly := invPoly A B
  mulLaw g h i := by
    rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [coord_left,mul_left,eval₂_rename,dup_comp (coord_left A B g) (coord_left A B h)]
      exact A.law.mulLaw _ _ _
    rw [coord_right,mul_right,eval₂_rename,dup_comp (coord_right A B g) (coord_right A B h)]
    exact B.law.mulLaw _ _ _
  invLaw g i := by
    rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [coord_left,inv_left,eval₂_rename,show coord A B g ∘ left A B = A.law.coord g.1
        from funext (coord_left A B g)]
      exact A.law.invLaw _ _
    rw [coord_right,inv_right,eval₂_rename,show coord A B g ∘ right A B = B.law.coord g.2
      from funext (coord_right A B g)]
    exact B.law.invLaw _ _
  mulDegree i := by
    rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [mul_left,wt_left]
      exact dup_degree (left_inj A B) (wt_left A B) (A.law.mulDegree j)
    rw [mul_right,wt_right]
    exact dup_degree (right_inj A B) (wt_right A B) (B.law.mulDegree j)
  invDegree i := by
    rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [inv_left,wt_left]
      exact rename_degree (left_inj A B) (wt_left A B) (A.law.invDegree j)
    rw [inv_right,wt_right]
    exact rename_degree (right_inj A B) (wt_right A B) (B.law.invDegree j)

abbrev table : Table (r+t) s D where
  G := A.G × B.G
  law := law A B
  zero := zero A B
  sorted := sorted A B
  closed := closed A B
  positive := A.positive
  bound i := by
    change weight A B i ≤ s
    rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [wt_left]; exact A.bound _
    rw [wt_right]; exact B.bound _
  product i := by
    change HeightAt D (mulPoly A B i)
    rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [mul_left]; exact rename_height (dup_inj (left_inj ..)) (A.product _)
    rw [mul_right]; exact rename_height (dup_inj (right_inj ..)) (B.product _)
  inverse i := by
    change HeightAt D (invPoly A B i)
    rcases cases' A B i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [inv_left]; exact rename_height (left_inj ..) (A.inverse _)
    rw [inv_right]; exact rename_height (right_inj ..) (B.inverse _)

end SarnakK.Hecke.CoordinateInverse.Table.Joint
