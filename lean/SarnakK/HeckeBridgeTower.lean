module

public import SarnakK.HeckeBridgeTarget

/-!
# Growth bounds for the iteration thresholds

The allowed envelope can absorb any fixed number of exponentials,
polynomials and sums over the preceding stages. The step recurrence
itself can have an exponential of a fixed power on the right.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open scoped Classical

def TowerBound (f : ℕ → ℕ) : Prop :=
  ∃ E : ℕ → ℕ, (∀ k, f k ≤ E k) ∧ ∀ k, E (k+1) ≤ 2^(E k)

namespace TowerBound
variable {f g : ℕ → ℕ}

theorem mono (hg : TowerBound g) (h : ∀ k, f k ≤ g k) : TowerBound f := by
  obtain ⟨E,hE,he⟩ := hg
  exact ⟨E,fun k => (h k).trans (hE k),he⟩

theorem const (c : ℕ) : TowerBound (fun _ => c) :=
  ⟨fun _ => c,fun _ => le_rfl,fun _ => Nat.lt_two_pow_self.le⟩

theorem index : TowerBound (fun k => k) :=
  ⟨_,fun _ => le_rfl,fun _ => Nat.lt_two_pow_self⟩

theorem maximum (hf : TowerBound f) (hg : TowerBound g) :
    TowerBound (fun k => max (f k) (g k)) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  exact ⟨fun k => max (A k) (B k),fun k => max_le_max (hA k) (hB k),
    fun k => max_le ((ha k).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      ((hb k).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))⟩

theorem exp (hf : TowerBound f) : TowerBound (fun k => 2^(f k)) := by
  obtain ⟨A,hA,ha⟩ := hf
  exact ⟨fun k => 2^(A k),fun k => Nat.pow_le_pow_right (by decide) (hA k),
    fun k => Nat.pow_le_pow_right (by decide) (ha k)⟩

theorem add (hf : TowerBound f) (hg : TowerBound g) : TowerBound (fun k => f k + g k) := by
  refine (((hf.maximum hg).maximum (const 8)).exp).mono fun k => ?_
  have hh := sixteen_le_pow (le_max_right (max (f k) (g k)) 8)
  omega

theorem mul (hf : TowerBound f) (hg : TowerBound g) : TowerBound (fun k => f k * g k) := by
  refine (hf.add hg).exp.mono fun k => ?_
  rw [pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le

theorem pow (hf : TowerBound f) (d : ℕ) : TowerBound (fun k => (f k)^d) := by
  induction d with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem shift (hf : TowerBound f) (i : ℕ) : TowerBound (fun k => f (k+i)) := by
  obtain ⟨E,hE,he⟩ := hf
  refine ⟨fun k => E (k+i),fun k => hE _,fun k => ?_⟩
  dsimp only
  rw [show k+1+i = k+i+1 by omega]
  exact he _

theorem prefixMax (hf : TowerBound f) :
    TowerBound (fun k => (Finset.range (k+1)).sup f) := by
  obtain ⟨E,hE,he⟩ := hf
  refine ⟨fun k => (Finset.range (k+1)).sup E,?_,?_⟩
  · intro k
    exact Finset.sup_le fun i hi => (hE i).trans (Finset.le_sup hi)
  intro k
  dsimp only
  rw [Finset.range_add_one,Finset.sup_insert]
  exact max_le ((he k).trans (Nat.pow_le_pow_right (by decide)
    (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self k))))) Nat.lt_two_pow_self.le

theorem sum (hf : TowerBound f) :
    TowerBound (fun k => ∑ j ∈ Finset.range k, f j) := by
  refine (index.mul hf.prefixMax).mono fun k => ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range k, (Finset.range (k+1)).sup f :=
      Finset.sum_le_sum (fun j hj =>
        Finset.le_sup (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self k))))
    _ = _ := by simp

theorem of_growth {r : ℕ} (hr : 1 ≤ r) (hp : ∀ k, 1 ≤ f k)
    (hg : ∀ k, f (k+1) ≤ 2^((f k)^r)) : TowerBound f := by
  refine ⟨fun k => 2^(r+1)*(f k)^r,fun k => ?_,fun k => ?_⟩
  · exact (le_self_pow₀ (hp k) (by omega : r ≠ 0)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hg k) r)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
  have h₁ : 1 ≤ (f k)^r := one_le_pow₀ (hp k)
  have h₂ : r+1+r ≤ 2^(r+1) := by
    rw [pow_succ]
    have h := Nat.lt_two_pow_self (n := r)
    omega
  calc
    _ ≤ (r+1)*(f k)^r+(f k)^r*r := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h₁) _
    _ = (r+1+r)*(f k)^r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₂

end TowerBound

theorem iterationBudget_iff {p : ℕ → JumpLimits} {N T : ℕ → ℕ} :
    IterationBudget p N T ↔
      TowerBound N ∧ TowerBound (fun k => (p k).width) ∧ TowerBound T := by
  constructor
  · rintro ⟨E,hg,hE⟩
    exact ⟨⟨E,fun k => (hE k).1,hg⟩,
      ⟨E,fun k => (Nat.le_mul_of_pos_right _ (by decide : 0 < 5)).trans (hE k).2.1,hg⟩,
      ⟨E,fun k => (hE k).2.2,hg⟩⟩
  rintro ⟨hN,hw,hT⟩
  obtain ⟨E,hE,hg⟩ := hN.maximum ((hw.mul (TowerBound.const 5)).maximum hT)
  exact ⟨E,hg,fun k => by simpa only [max_le_iff] using hE k⟩

end SarnakK.Hecke
