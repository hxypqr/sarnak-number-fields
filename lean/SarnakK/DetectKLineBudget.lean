module

public import SarnakK.DetectKLineTest

/-! # Balancing the two box lengths against the horizontal height -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}

open Central
local notation "dK" => Module.finrank ℚ K
variable {N R W : ℕ} {U : Slice A}

variable {D E ℓ : ℕ}

def lineCost (ℓ r D : ℕ) := 2 + 2*(D+1)*r + 2*D + (ℓ+1)

theorem lineCost_tower {u w : ℕ → ℕ} (ℓ : ℕ) (hu : TowerBound u) (hw : TowerBound w) :
    TowerBound (fun n => lineCost ℓ (u n) (w n)) :=
  (((TowerBound.const 2).add (((TowerBound.const 2).mul (hw.add (TowerBound.const 1))).mul hu)).add
    ((TowerBound.const 2).mul hw)).add (TowerBound.const (ℓ+1))

theorem line_budget (ℓ r D : ℕ) (hb : 11 ≤ B) :
    8*B*(ℓ+1) ≤ B^lineCost ℓ r D ∧ (8*B)^D ≤ B^lineCost ℓ r D ∧
    8*B*(2*(8*B)^D+1)^r ≤ B^lineCost ℓ r D := by
  have hp : 0 < B := by omega
  have h₁ : 8*B ≤ B^2 := by rw [sq]; gcongr; omega
  have h₂ : (8*B)^D ≤ B^(2*D) := by rw [pow_mul]; gcongr
  have h₃ : ℓ+1 ≤ B^(ℓ+1) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)
  have h₄ : 2*(8*B)^D+1 ≤ B^(2*(D+1)) := by
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left h₁ _)
    rw [pow_succ]
    have h : 3*(8*B)^D ≤ (8*B)^D*(8*B) := by rw [Nat.mul_comm 3]; gcongr; omega
    have : 0 < (8*B)^D := by positivity
    omega
  refine ⟨(Nat.mul_le_mul h₁ h₃).trans ?_,h₂.trans ?_,
    (Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₄ r)).trans ?_⟩
  · rw [← pow_add]
    exact Nat.pow_le_pow_right hp (by unfold lineCost; omega)
  · exact Nat.pow_le_pow_right hp (by unfold lineCost; omega)
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right hp (by unfold lineCost; omega)

theorem line_length (hb : 0 < B) (hp : 8*B*(ℓ+1) ≤ P)
    (hl : P^(E+E+1) ≤ L) :
    ∃ N : ℕ, P^E ≤ N ∧ 4*B*ℓ*(N*P^E) ≤ L ∧ L ≤ P*(N*P^E) := by
  let H := 4*B*(ℓ+1)
  let R := P^E
  let N := L/(H*R)
  have h₁ : 2*H ≤ P := by unfold H; linarith
  have h₂ : 0 < P := lt_of_lt_of_le (by positivity) hp
  have h₃ : 0 < H*R := by unfold H R; positivity
  have hn : R ≤ N := by
    apply (Nat.le_div_iff_mul_le h₃).mpr
    refine le_trans ?_ hl
    rw [pow_succ,pow_add]
    unfold R
    rw [show P^E*(H*P^E) = P^E*P^E*H by ring]
    gcongr
    omega
  have hn' : 0 < N := lt_of_lt_of_le (by unfold R; positivity) hn
  refine ⟨N,hn,?_,?_⟩
  · change 4*B*ℓ*(N*R) ≤ _
    rw [show 4*B*ℓ*(N*R) = N*(4*B*ℓ*R) by ring]
    exact (Nat.mul_le_mul_left N (Nat.mul_le_mul_right R (Nat.mul_le_mul_left _ (Nat.le_succ _)))).trans
      (Nat.div_mul_le_self _ _)
  have ht : L < (N+1)*(H*R) := (Nat.div_lt_iff_lt_mul h₃).mp (Nat.lt_succ_self N)
  calc
    L ≤ 2*N*(H*R) := ht.le.trans (Nat.mul_le_mul_right _ (by omega))
    _ = 2*H*(N*R) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₁

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
