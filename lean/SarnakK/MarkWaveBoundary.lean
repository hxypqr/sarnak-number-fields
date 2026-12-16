module

public import SarnakK.MarkWaveMesh

/-!
# Counting cells met by a hyperplane

Translate the sites of all cut cells along a coordinate on which
the absolute slope is maximal. H disjoint translates fit inside a
cube of side 3N. No regularity of the choice of the cut is needed.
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
variable {N H : ℕ} {L : Type} {π : ↥(cube e N) → L}

def crosses (π : ↥(cube e N) → L) (u : LinearCut K) (x : ↥(cube e N)) : Prop :=
  ∃ y, π x = π y ∧ ¬ (cutAt u x.val ↔ cutAt u y.val)

theorem Fine.near (h : Fine e H π) (hH : 0 < H)
    {u : LinearCut K} {j : J} (hj : ∀ i, |u.1 (timeBasis e i)| ≤ |u.1 (timeBasis e j)|)
    {x : ↥(cube e N)} (hx : crosses π u x) :
    0 < |u.1 (timeBasis e j)| ∧
    2 * (H:ℝ) * |u.1 x.val - u.2| ≤ N * |u.1 (timeBasis e j)| := by
  obtain ⟨y,he,hd⟩ := hx
  have hh := h.linear u.1 j hj he
  have hn : u.1 x.val ≠ u.1 y.val := by
    intro hxy
    exact hd (by rw [cutAt,cutAt,hxy])
  have hp : 0 < |u.1 x.val-u.1 y.val| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hb : |u.1 x.val-u.2| ≤ |u.1 x.val-u.1 y.val| := by
    unfold cutAt at hd
    rcases le_or_gt u.2 (u.1 x.val) with h₁|h₁
    · have h₂ := lt_of_not_ge (fun h₂ => hd (iff_of_true h₁ h₂))
      rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr (h₂.le.trans h₁))]
      linarith
    · have h₂ := le_of_not_gt (fun h₂ => hd (iff_of_false h₁.not_ge h₂.not_ge))
      rw [abs_of_neg (sub_neg.mpr h₁),abs_of_neg (sub_neg.mpr (h₁.trans_le h₂))]
      linarith
  refine ⟨?_,(mul_le_mul_of_nonneg_left hb (by positivity)).trans hh⟩
  exact pos_of_mul_pos_right ((by positivity : 0 < 2*(H:ℝ)*|u.1 x.val-u.1 y.val|).trans_le hh)
    (Nat.cast_nonneg _)

def rayShift (e : Coordinates K) (j : J) (x : 𝓞 K) (l : ℕ) :=
  x + l • timeBasis e j

theorem ray_mem (j : J) {l : ℕ} (hl : l ≤ 2*N) (x : ↥(cube e N)) :
    rayShift e j x.val l ∈ cube e (3*N) := by
  rw [mem_cube_coords]
  intro i
  obtain ⟨h₁,h₂⟩ := (mem_cube_coords e _ _).mp x.property i
  simp only [rayShift,map_add,map_nsmul,timeBasis,AddEquiv.apply_symm_apply,Pi.add_apply,
    Pi.smul_apply,Pi.single_apply]
  split <;> simp <;> omega

theorem Fine.ray_unique (h : Fine e H π) (hH : 0 < H)
    {u : LinearCut K} {j : J} (hj : ∀ i, |u.1 (timeBasis e i)| ≤ |u.1 (timeBasis e j)|)
    {x y : ↥(cube e N)} (hx : crosses π u x) (hy : crosses π u y)
    {a b : ℕ} (he : rayShift e j x.val a = rayShift e j y.val b) :
    H * b ≤ H * a + N := by
  obtain ⟨hp,h₁⟩ := h.near hH hj hx
  have h₂ := (h.near hH hj hy).2
  have hs : u.1 x.val - u.1 y.val = ((b:ℝ)-a) * u.1 (timeBasis e j) := by
    have ht := congrArg u.1 he
    simp only [rayShift,map_add,map_nsmul] at ht
    simp only [nsmul_eq_mul] at ht
    linarith only [ht]
  have hh := abs_sub_le (u.1 x.val) u.2 (u.1 y.val)
  rw [hs,abs_mul,abs_sub_comm u.2] at hh
  have hb := (mul_le_mul_of_nonneg_right (le_abs_self ((b:ℝ)-a)) hp.le).trans hh
  have hh' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg H)
  have hv : (H:ℝ)*b ≤ H*a + (N:ℝ) := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hh',h₁,h₂]
  exact_mod_cast hv

end SarnakK.PrimeTransfer.MarkWave
