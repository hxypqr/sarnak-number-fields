module

public import SarnakK.HeckeBridgeCuts
public import SarnakK.TimeMultiplication

/-!
# A coordinate mesh independent of all hyperplanes

The label is obtained by dividing the scaled integer coordinates by
the side of the cube. The separation estimate is valid also when the
mesh width is smaller than one lattice spacing.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
variable {N H : ℕ} {L : Type}

def Fine (e : Coordinates K) (H : ℕ) (π : ↥(cube e N) → L) : Prop :=
  ∀ x y, π x = π y → ∀ i : J,
    2 * (dK:ℝ) * H * |(e (x.val-y.val) i:ℝ)| ≤ N

theorem Fine.refine {π : ↥(cube e N) → L} {L' : Type} {σ : ↥(cube e N) → L'}
    (h : Fine e H π) (he : ∀ x y, σ x = σ y → π x = π y) : Fine e H σ :=
  fun x y hxy => h x y (he x y hxy)

theorem mesh (e : Coordinates K) (hN : 0 < N) (hH : 0 < H) :
    ∃ π : ↥(cube e N) → (J → Fin (2*dK*H)), Fine e H π := by
  let m := 2*dK*H
  have hd : 0 < dK := Module.finrank_pos
  have hm : 0 < m := by unfold m; positivity
  let v (x : ↥(cube e N)) (i : J) := (e x.val i).toNat
  have hv (x i) : v x i < N := by
    have h := (mem_cube_coords e _ _).mp x.property i
    unfold v
    omega
  let π (x : ↥(cube e N)) (i : J) : Fin m :=
    ⟨v x i*m/N,(Nat.div_lt_iff_lt_mul hN).mpr
      ((Nat.mul_lt_mul_of_pos_right (hv x i) hm).trans_eq (mul_comm _ _))⟩
  refine ⟨π,?_⟩
  intro x y hxy i
  have he : v x i*m/N = v y i*m/N := congrArg Fin.val (congrFun hxy i)
  have h₁ : v x i*m ≤ v y i*m + N :=
    (Nat.lt_div_mul_add hN).le.trans (by rw [he]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  have h₂ : v y i*m ≤ v x i*m + N :=
    (Nat.lt_div_mul_add hN).le.trans (by rw [← he]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  have he' (z : ↥(cube e N)) : (v z i:ℝ) = (e z.val i:ℝ) := by
    unfold v
    rw [← Int.cast_natCast,Int.toNat_of_nonneg ((mem_cube_coords e _ _).mp z.property i).1]
  rw [map_sub,Pi.sub_apply,Int.cast_sub,← he',← he',
    show 2*(dK:ℝ)*H = (m:ℝ) by unfold m; push_cast; rfl,
    mul_comm _ |(v x i:ℝ)-v y i|,← abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),
    ← abs_mul,sub_mul,abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast h₂
  · rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : v x i*m ≤ N + v y i*m)

theorem linear_coords (e : Coordinates K) (u : 𝓞 K →+ ℝ) (x : 𝓞 K) :
    u x = ∑ j, (e x j : ℝ) * u (timeBasis e j) := by
  have he : (∑ i, (e x i) • timeBasis e i) = x := by
    apply e.injective
    funext j
    simp only [map_sum,map_zsmul,Finset.sum_apply,timeBasis,AddEquiv.apply_symm_apply,
      Pi.smul_apply,Pi.single_apply,smul_ite,smul_zero]
    simp
  have hu := congrArg u he.symm
  simp only [map_sum,map_zsmul] at hu
  simpa only [zsmul_eq_mul] using hu

theorem Fine.linear {π : ↥(cube e N) → L} (h : Fine e H π)
    (u : 𝓞 K →+ ℝ) (j : J) (hj : ∀ i, |u (timeBasis e i)| ≤ |u (timeBasis e j)|)
    {x y : ↥(cube e N)} (he : π x = π y) :
    2 * (H:ℝ) * |u x.val-u y.val| ≤ N * |u (timeBasis e j)| := by
  have hd : 0 < (dK:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [← map_sub,linear_coords e u]
  apply le_of_mul_le_mul_left _ hd
  rw [← mul_assoc,show (dK:ℝ) * (2 * H) = 2*dK*H by ring]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ => (N:ℝ)*|u (timeBasis e j)|) ?_).trans_eq ?_
  · intro i _
    rw [abs_mul,← mul_assoc]
    exact mul_le_mul (h x y he i) (hj i) (abs_nonneg _) (by positivity)
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end SarnakK.PrimeTransfer.MarkWave
