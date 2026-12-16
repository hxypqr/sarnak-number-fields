module

public import SarnakK.HeckeBridgeCounted
public import SarnakK.TowerCutoffs

/-!
# A single pullback cost and the sequence of correlation thresholds
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

variable {δ M T c : ℝ} {v : ℕ → ℝ} {n : ℕ → ℕ}

structure JumpScale (δ M T c : ℝ) (v : ℕ → ℝ) (n : ℕ → ℕ) : Prop where
  start : v 0 = δ
  pos : ∀ j, 0 < v j
  count : ∀ j, n j = jumpCount (v j) M T
  next : ∀ j, v (j+1) = min (v j / 2) (jumpBias (v j) M c (n j))
  inv : RealTowerBound (fun j => (v j)⁻¹)
  depth : TowerBound n

theorem jump_scale (hM : 0 < M) (hT : 0 ≤ T) (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ v n, JumpScale δ M T c v n := by
  obtain ⟨R,hR⟩ := exists_nat_gt (max 64 (max M (max T c)))
  obtain ⟨hR,h₁,h₂,h₃⟩ := (show (64:ℝ) < R ∧ M < R ∧ T < R ∧ c < R by
    simpa only [max_lt_iff] using hR)
  have hR' : 64 ≤ R := by exact_mod_cast hR.le
  let X := {x : ℝ // 0 < x}
  let w : ℕ → X := Nat.rec (motive := fun _ => X) ⟨δ,hδ⟩ fun _ x =>
    ⟨min (x.val / 2) (jumpBias x.val M c (jumpCount x.val M T)),
      lt_min (half_pos x.property) (jumpBias_pos x.property hM _ _)⟩
  let v (j : ℕ) := (w j).val
  let n (j : ℕ) := jumpCount (v j) M T
  let I (j : ℕ) := biasIndex R (v j)
  have hi (j : ℕ) : R ≤ I j := le_max_left _ _
  have hp (j : ℕ) : 0 < v j := (w j).property
  have hn (j : ℕ) : n j ≤ I j^6 :=
    jumpCount_bound hM hT (hR'.trans (hi j))
      (h₁.le.trans (Nat.cast_le.mpr (hi j))) (h₂.le.trans (Nat.cast_le.mpr (hi j)))
      (hp j) (biasIndex_bound R _)
  have hnext (j : ℕ) : v (j+1) = min (v j / 2) (jumpBias (v j) M c (n j)) := rfl
  have hb : TowerBound I := by
    apply TowerBound.of_growth (r := 1+10) (by decide)
    · exact fun j => (by omega : 1 ≤ R).trans (hi j)
    intro j
    unfold I
    rw [hnext]
    apply biasIndex_step (hp j) hM hR' h₁.le (hn j) hc
    rw [pow_one]
    exact h₃.le.trans (by exact_mod_cast (hi j).trans Nat.lt_two_pow_self.le)
  exact ⟨v,n,rfl,hp,fun _ => rfl,hnext,⟨_,hb,fun _ => biasIndex_bound _ _⟩,
    (hb.pow 6).mono hn⟩

namespace JumpScale

variable (h : JumpScale δ M T c v n)

include h in
theorem denominator : RealTowerBound (fun m => jumpDenom (v m) M (n m)) := by
  have hv (m) := (inv_pos.mpr (h.pos m)).le
  have h₁ := (RealTowerBound.const 1).add ((RealTowerBound.const 4).mul h.inv hv)
  have h₂ := (RealTowerBound.const (64*M)).mul (h.inv.pow hv 2) (fun _ => sq_nonneg _)
  have h₃ := ((RealTowerBound.const 12).mul h.depth.real (fun _ => Nat.cast_nonneg _)).mul h.inv hv
  exact (h₁.add h₂).add h₃

include h in
theorem bias : RealTowerBound (fun m => (jumpBias (v m) M c (n m))⁻¹) := by
  simp only [jumpBias,inv_inv]
  exact h.denominator.mul ((RealTowerBound.const (1+c^2)).variable_pow
    (fun _ => by positivity) h.depth) (fun _ => by positivity)

include h in
theorem error (hM : 0 < M) {G : ℕ → ℝ} (hG : RealTowerBound G) (hg : ∀ m, 0 ≤ G m) :
    RealTowerBound (fun m => (jumpError (v m) M (G m) (n m))⁻¹) := by
  simp only [jumpError,inv_inv]
  have hw := (RealTowerBound.const 20).mul (hG.add (.const 1))
    (fun m => add_nonneg (hg m) zero_le_one)
  exact (RealTowerBound.const 1).add (hw.mul h.denominator
    (fun m => (jumpDenom_pos (h.pos m) hM (n m)).le))

end JumpScale
end SarnakK.Hecke
