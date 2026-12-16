module

public import SarnakK.MarkWaveLower
public import SarnakK.MarkWaveFaces

/-!
# Parallel translates separating the sites that cross an affine cut
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

open Hecke OrdinaryLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
variable {e : Coordinates K} {p : 𝓞 K} {q L H N : ℕ}

def crossing (e : Coordinates K) (p : 𝓞 K) (q L : ℕ) (u : LinearCut K)
    (x : 𝓞 K) : Prop :=
  ∃ t ∈ cube e L, ¬ (cutAt u x ↔ cutAt u (x + p*(q • t)))

def spacing (d q L : ℕ) := 2 * (d*q*L) + 1

theorem jump_slope (u : LinearCut K) (j : J)
    (hj : ∀ i : J, |u.1 (p*timeBasis e i)| ≤ |u.1 (p*timeBasis e j)|)
    {t : 𝓞 K} (ht : t ∈ cube e L) :
    |u.1 (p*(q • t))| ≤ ((dK*q*L:ℕ):ℝ) * |u.1 (p*timeBasis e j)| := by
  let a : 𝓞 K →+ ℝ := u.1.comp (AddMonoidHom.mulLeft p)
  have hb : |a t| ≤ (dK:ℝ) * (L*|a (timeBasis e j)|) := by
    rw [linear_coords e a]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ => (L:ℝ)*|a (timeBasis e j)|) ?_).trans_eq
        (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]))
    intro i _
    rw [abs_mul]
    obtain ⟨h₁,h₂⟩ := (mem_cube_coords e _ _).mp ht i
    have he : |(e t i:ℝ)| ≤ L := by
      rw [abs_of_nonneg (by exact_mod_cast h₁ : (0:ℝ) ≤ e t i)]
      exact_mod_cast h₂.le
    exact mul_le_mul he (hj i) (abs_nonneg _) (Nat.cast_nonneg _)
  change |a (q • t)| ≤ _ * |a (timeBasis e j)|
  rw [map_nsmul,nsmul_eq_mul,abs_mul,Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg q)).trans_eq (by push_cast; ring)

theorem crossing.near {x : 𝓞 K} {u : LinearCut K}
    (hx : crossing e p q L u x) (j : J)
    (hj : ∀ i : J, |u.1 (p*timeBasis e i)| ≤ |u.1 (p*timeBasis e j)|) :
    0 < |u.1 (p*timeBasis e j)| ∧
    |u.1 x - u.2| ≤ ((dK*q*L:ℕ):ℝ) * |u.1 (p*timeBasis e j)| := by
  obtain ⟨t,ht,hn⟩ := hx
  simp only [cutAt,map_add] at hn
  have hp : u.1 (p*(q • t)) ≠ 0 := fun h => hn (by rw [h,add_zero])
  have hh := jump_slope (q := q) u j hj ht
  refine ⟨pos_of_mul_pos_right ((abs_pos.mpr hp).trans_le hh) (Nat.cast_nonneg _),?_⟩
  refine (le_trans ?_ hh)
  by_cases he : u.2 ≤ u.1 x
  · have ha := lt_of_not_ge (fun h => hn (iff_of_true he h))
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    linarith only [ha,neg_le_abs (u.1 (p*(q • t)))]
  · have ha := le_of_not_gt (fun h => hn (iff_of_false he h.not_ge))
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge he))]
    linarith only [ha,le_abs_self (u.1 (p*(q • t)))]

theorem crossing.separate {x y : 𝓞 K} {u : LinearCut K}
    (hx : crossing e p q L u x) (hy : crossing e p q L u y) (j : J)
    (hj : ∀ i : J, |u.1 (p*timeBasis e i)| ≤ |u.1 (p*timeBasis e j)|) {a b : ℕ}
    (he : x + (a*spacing dK q L) • (p*timeBasis e j) =
      y + (b*spacing dK q L) • (p*timeBasis e j)) : b ≤ a := by
  obtain ⟨hp,h₁⟩ := hx.near j hj
  have h₂ := (hy.near j hj).2
  have h := congrArg u.1 he
  simp only [map_add,map_nsmul] at h
  simp only [nsmul_eq_mul,Nat.cast_mul] at h
  have h₃ : u.1 x - u.1 y = ((b:ℝ)-a)*spacing dK q L*u.1 (p*timeBasis e j) := by
    linarith only [h]
  have h₄ := abs_sub_le (u.1 x) u.2 (u.1 y)
  rw [h₃,abs_mul,abs_sub_comm u.2] at h₄
  by_contra! hn
  have hn' : (a:ℝ)+1 ≤ b := by exact_mod_cast hn
  have h₅ : (spacing dK q L:ℝ) ≤ |((b:ℝ)-a)*spacing dK q L| :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hn'])).trans (le_abs_self _)
  have h₆ := (mul_le_mul_of_nonneg_right h₅ hp.le).trans h₄
  rw [spacing,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at h₆
  linarith only [h₁,h₂,h₆,hp]

end SarnakK.PrimeTransfer.MarkWave
