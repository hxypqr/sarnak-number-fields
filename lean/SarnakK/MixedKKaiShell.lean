module

public import SarnakK.MixedKKaiGate

/-!
# Choice of cell width and boundary counts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


open OrdinaryLaw

def mesh (N : ℕ) (D : ℝ) := ⌊(N:ℝ)/D⌋₊

def stripCost (d : ℕ) := 8 * (d:ℝ) * 11^d

theorem stripCost_nonneg (d : ℕ) : 0 ≤ stripCost d := by unfold stripCost; positivity

theorem mesh_bounds {N : ℕ} {D : ℝ} (hD : 1 ≤ D) (hN : D ≤ (N:ℝ)) :
    let H := mesh N D
    1 ≤ H ∧ (H:ℝ) ≤ (N:ℝ)/D ∧ (N:ℝ) ≤ 2*D*H := by
  intro H
  have hd := zero_lt_one.trans_le hD
  have hH : 1 ≤ H := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hd).mpr hN)
  have hu : (H:ℝ) ≤ (N:ℝ)/D := Nat.floor_le (by positivity)
  have hl : (N:ℝ)/D < H+1 := Nat.lt_floor_add_one _
  refine ⟨hH,hu,?_⟩
  have h := (div_lt_iff₀ hd).mp hl
  nlinarith [(show (1:ℝ) ≤ H by exact_mod_cast hH)]

theorem head_count (e : Coordinates K) (N : ℕ) :
    ((centredBox e N).card:ℝ) = (2*(N:ℝ)+1)^dK := by
  rw [centredBox_card,Nat.floor_natCast]
  push_cast
  rfl

theorem label_count (e : Coordinates K) {N : ℕ} {D : ℝ} (hD : 1 ≤ D) (hN : D ≤ (N:ℝ)) :
    ((labels e N (mesh N D)).card:ℝ) ≤ (7*D)^dK := by
  let H := mesh N D
  obtain ⟨h₁,_,h₃⟩ := mesh_bounds hD hN
  have h₄ : ((N/H:ℕ):ℝ) ≤ 2*D := by
    have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H from h₁)
    exact le_of_mul_le_mul_right
      ((show ((N/H:ℕ):ℝ)*H ≤ N by exact_mod_cast Nat.div_mul_le_self N H).trans h₃) hp
  rw [labels,head_count,Nat.cast_add,Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) (by change ((N/mesh N D:ℕ):ℝ) ≤ 2*D at h₄; linarith) _

theorem shell_count_bound (e : Coordinates K) {N : ℕ} {D : ℝ}
    (hD : 1 ≤ D) (hN : D ≤ (N:ℝ)) :
    ((shell e N (mesh N D)).card:ℝ) ≤ stripCost dK * (N:ℝ)^dK / D := by
  let H := mesh N D
  obtain ⟨_,hH,_⟩ := mesh_bounds hD hN
  have hd := zero_lt_one.trans_le hD
  have hHN : (H:ℝ) ≤ N := hH.trans (div_le_self (by positivity) hD)
  have h₁ : centredBox e N ⊆ centredBox e (↑(N+4*H):ℝ) := by
    intro x hx
    rw [mem_centredBox,Nat.floor_natCast] at hx ⊢
    exact fun j => (hx j).trans (Nat.le_add_right _ _)
  change ((shell e N H).card:ℝ) ≤ _
  rw [shell,Finset.card_sdiff_of_subset h₁,Nat.cast_sub (Finset.card_le_card h₁),
    head_count,head_count,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hx : max |2*((N:ℝ)+4*H)+1| |2*(N:ℝ)+1| ≤ 11*N := by
    simp only [abs_of_nonneg (by positivity : 0 ≤ 2*((N:ℝ)+4*H)+1),
      abs_of_nonneg (by positivity : 0 ≤ 2*(N:ℝ)+1),max_le_iff]
    constructor <;> linarith
  have hy : |2*((N:ℝ)+4*H)+1-(2*(N:ℝ)+1)| ≤ 8*((N:ℝ)/D) := by
    rw [show 2*((N:ℝ)+4*H)+1-(2*(N:ℝ)+1) = 8*H by ring,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hH (by norm_num)
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le ..).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_right hy (by positivity))
      (pow_le_pow_left₀ (by positivity) hx _) (by positivity) (by positivity)).trans ?_))
  rw [mul_pow,stripCost]
  have h₀ : 0 < dK := Module.finrank_pos
  calc
    _ = 8*(dK:ℝ)*11^(dK-1)*((N:ℝ)^(dK-1)*N)/D := by ring
    _ ≤ _ := by
      rw [← pow_succ,Nat.sub_add_cancel h₀]
      gcongr
      · norm_num
      · omega

end SarnakK.PrimeClasses.Kai
