module

public import SarnakK.MixedKKaiPatches

/-!
# A finite cover with explicit size and modulus
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Nil
open Filter NumberField PrimeTransfer OrdinaryLaw
open scoped Classical BigOperators


variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "R" => 𝓞 K
local notation "dK" => Module.finrank ℚ K
variable {N D L H B s k E j d : ℕ} {ι : Type} [Fintype ι]

def patchCount (d L : ℕ) := (7*L)^d
def patchLip (d L : ℕ) := (patchCount d L+1)*(2*L)

theorem patch_cover (e : Coordinates K) (hL : 0 < L) (hN : L ≤ N) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → R) (w : ι → R → ℝ),
      Fintype.card ι ≤ patchCount dK L ∧ Patches e N L (patchLip dK L) c w := by
  let H := mesh N L
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₂ : (L:ℝ) ≤ N := Nat.cast_le.mpr hN
  obtain ⟨hH,hu,hl⟩ := mesh_bounds h₁ h₂
  have hH' : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have hn := zero_lt_one.trans_le (h₁.trans h₂)
  let I := ↥(labels e N H)
  have hcard : Fintype.card I ≤ patchCount dK L := by
    unfold I patchCount H
    rw [Fintype.card_coe]
    exact_mod_cast label_count e h₁ h₂
  obtain ⟨c,hc,hc'⟩ := centers e N hH
  let a (i : I) := cellTent e H (c i)
  let S (x : R) := max (∑ i, a i x) 1
  have ha (i : I) (x : R) : 0 ≤ a i x := le_max_right ..
  have hs (x : R) : 1 ≤ S x := le_max_right ..
  have hb (i : I) (x : R) : a i x ≤ S x :=
    (Finset.single_le_sum (fun j _ => ha j x) (Finset.mem_univ i)).trans (le_max_left ..)
  refine ⟨I, inferInstance,c,fun i x => a i x / S x,hcard,hc,?_,
    fun i x => div_nonneg (ha i x) (zero_le_one.trans (hs x)),
    fun i x => (div_le_one (zero_lt_one.trans_le (hs x))).mpr (hb i x),?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hc' x hx
    have h : 1 ≤ ∑ j, a j x := by
      refine le_trans (show 1 ≤ a i x from ?_)
        (Finset.single_le_sum (fun j _ => ha j x) (Finset.mem_univ i))
      exact le_trans (by linarith [(div_le_one hH').mpr hi] :
        (1:ℝ) ≤ 2 - ‖rawTime e x - rawTime e (c i)‖/H) (le_max_left ..)
    rw [← Finset.sum_div,show S x = ∑ j, a j x from max_eq_left h,
      div_self (zero_lt_one.trans_le h).ne']
  · intro i x y
    let δ := ‖rawTime e x - rawTime e y‖
    have hδ : 0 ≤ δ := norm_nonneg _
    have ht : |S x-S y| ≤ Fintype.card I * (δ/H) := by
      unfold S
      refine (abs_max_sub_max_le_abs ..).trans ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs ..).trans
        ((Finset.sum_le_sum (fun j _ => cellTent_lip e H (c j) x y)).trans ?_)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    refine (normalize_lip (hs x) (hs y) (ha i y) (hb i y)).trans
      ((add_le_add (cellTent_lip e H (c i) x y) ht).trans ?_)
    have he : (N:ℝ)/H ≤ 2*L := (div_le_iff₀ hH').mpr hl
    calc
      _ = ((Fintype.card I:ℝ)+1)*((N:ℝ)/H)/N*δ := by unfold δ; field_simp; ring
      _ ≤ _ := by
        unfold patchLip
        rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul (add_le_add (Nat.cast_le.mpr hcard) le_rfl) he (by positivity)
            (by positivity)) hn.le) hδ
  intro i x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num))
  by_contra! h
  have hh := (lt_div_iff₀ hH').mpr h
  exact hx (by unfold a cellTent; rw [max_eq_right (by linarith),zero_div])

end SarnakK.PrimeClasses.Kai.Vaughan.Nil
