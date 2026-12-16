module

public import SarnakK.MarkWaveBoundary
public import SarnakK.BallEnclosure

/-!
# A simultaneous exceptional set for small translates of linear cuts
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

open NumberField OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {N H k : ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

private def cutSlab (e : Coordinates K) (N H : ℕ) (u : LinearCut K) (j : J) :=
  (centredBox e N).filter fun x =>
    0 < |u.1 (timeBasis e j)| ∧ |u.1 x - u.2| ≤ (dK:ℝ) * H * |u.1 (timeBasis e j)|

private theorem cutSlab_change (e : Coordinates K) {u : LinearCut K} (j : J)
    (hj : ∀ i, |u.1 (timeBasis e i)| ≤ |u.1 (timeBasis e j)|)
    {x a b : 𝓞 K} (hx : ∀ i, |(e x i : ℝ)| ≤ N)
    (ha : a ∈ cube e H) (hb : b ∈ cube e H)
    (hd : ¬ (cutAt u (x+a-b) ↔ cutAt u x)) : x ∈ cutSlab e N H u j := by
  have h₀ : x ∈ centredBox e N := by
    rw [mem_centredBox,Nat.floor_natCast]
    intro i
    exact_mod_cast (show ((e x i).natAbs:ℝ) ≤ N by simpa using hx i)
  have hu : |u.1 (x+a-b) - u.1 x| ≤ (dK:ℝ) * H * |u.1 (timeBasis e j)| := by
    rw [← map_sub,show x+a-b-x = a-b by abel,linear_coords e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (H:ℝ)*|u.1 (timeBasis e j)|) ?_).trans_eq ?_
    · intro i _
      rw [abs_mul,map_sub,Pi.sub_apply]
      have ha' := (mem_cube_coords e _ _).mp ha i
      have hb' := (mem_cube_coords e _ _).mp hb i
      have he : |((e a i - e b i : ℤ):ℝ)| ≤ H := by
        exact_mod_cast (show |e a i - e b i| ≤ (H:ℤ) by rw [abs_le]; omega)
      exact mul_le_mul he (hj i) (abs_nonneg _) (by positivity)
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
  have hn : u.1 (x+a-b) ≠ u.1 x := by
    intro he
    exact hd (by rw [cutAt,cutAt,he])
  refine Finset.mem_filter.mpr ⟨h₀,pos_of_mul_pos_right
    ((abs_pos.mpr (sub_ne_zero.mpr hn)).trans_le hu) (by positivity),?_⟩
  unfold cutAt at hd
  refine le_trans ?_ hu
  rcases le_or_gt u.2 (u.1 x) with h|h
  · have hh := lt_of_not_ge (fun he => hd (iff_of_true he h))
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_neg (sub_neg.mpr (hh.trans_le h))]
    linarith
  · have hh := le_of_not_gt (fun he => hd (iff_of_false he.not_ge h.not_ge))
    rw [abs_of_neg (sub_neg.mpr h),abs_of_nonneg (sub_nonneg.mpr (h.le.trans hh))]
    linarith

private theorem cutSlab_ray (e : Coordinates K) {u : LinearCut K} {j : J}
    {x y : 𝓞 K} (hx : x ∈ cutSlab e N H u j) (hy : y ∈ cutSlab e N H u j)
    {a b : ℕ} (he : rayShift e j x a = rayShift e j y b) :
    b ≤ a + 2*dK*H := by
  obtain ⟨hp,h₁⟩ := (Finset.mem_filter.mp hx).2
  have h₂ := (Finset.mem_filter.mp hy).2.2
  have hs : u.1 x - u.1 y = ((b:ℝ)-a) * u.1 (timeBasis e j) := by
    have ht := congrArg u.1 he
    simp only [rayShift,map_add,map_nsmul] at ht
    simp only [nsmul_eq_mul] at ht
    linarith only [ht]
  have hh := abs_sub_le (u.1 x) u.2 (u.1 y)
  rw [hs,abs_mul,abs_sub_comm u.2] at hh
  have hb := (mul_le_mul_of_nonneg_right (le_abs_self ((b:ℝ)-a)) hp.le).trans hh
  have ht : (b:ℝ) ≤ a + 2*dK*H := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [h₁,h₂,hb]
  exact_mod_cast ht

private theorem cutSlab_pack (e : Coordinates K) (hN : 0 < N) (H : ℕ)
    (u : LinearCut K) (j : J) :
    (cutSlab e N H u j).card * N ≤ (3*N)^dK * (2*dK*H+1) := by
  let m := 2*dK*H + 1
  let L := (N-1)/m + 1
  let D := cutSlab e N H u j
  let c := e.symm (fun _ => (N:ℤ))
  have hm : 0 < m := Nat.succ_pos _
  have hL : N ≤ L*m :=
    Nat.le_of_pred_lt ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _))
  have hi (x : ↥D) (r : Fin L) : c + rayShift e j x.val (r.val*m) ∈ cube e (3*N) := by
    have hr : r.val*m ≤ N-1 :=
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ r.isLt)).trans (Nat.div_mul_le_self _ _)
    rw [mem_cube_coords]
    intro i
    have hx := (mem_centredBox e _ _).mp (Finset.mem_filter.mp x.property).1 i
    rw [Nat.floor_natCast] at hx
    simp only [c,rayShift,map_add,map_nsmul,timeBasis,AddEquiv.apply_symm_apply,
      Pi.add_apply,Pi.smul_apply,Pi.single_apply]
    split <;> simp <;> omega
  let g (z : ↥D × Fin L) : ↥(cube e (3*N)) := ⟨_,hi z.1 z.2⟩
  have ho (z w : ↥D × Fin L) (he : g z = g w) : w.2.val ≤ z.2.val := by
    have h := cutSlab_ray e z.1.property w.1.property
      (a := z.2.val*m) (b := w.2.val*m) (add_left_cancel (congrArg Subtype.val he))
    by_contra! hn
    have h' := Nat.mul_le_mul_right m hn
    rw [Nat.succ_mul] at h'
    unfold m at *
    omega
  have hg : Function.Injective g := by
    intro z w he
    have hr := Nat.le_antisymm (ho w z he.symm) (ho z w he)
    have h : rayShift e j z.1.val (z.2.val*m) = rayShift e j w.1.val (w.2.val*m) :=
      add_left_cancel (congrArg Subtype.val he)
    rw [hr,rayShift,rayShift] at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) (Fin.ext hr)
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_coe,card_cube] at hc
  exact (Nat.mul_le_mul_left D.card hL).trans
    ((Nat.mul_assoc D.card L m).symm.le.trans (Nat.mul_le_mul_right m hc))

private theorem cutSlab_count (e : Coordinates K) (hN : 0 < N) (hH : 0 < H)
    (u : LinearCut K) (j : J) :
    (cutSlab e N H u j).card ≤ 10^dK * H * N^(dK-1) := by
  have ha (d : ℕ) : 2*d+1 ≤ 3^d := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ]; omega
  have hm : 2*dK*H+1 ≤ 3^dK*H :=
    (show 2*dK*H+1 ≤ (2*dK+1)*H by rw [add_mul,one_mul]; omega).trans
      (Nat.mul_le_mul_right _ (ha _))
  have hd : 0 < dK := Module.finrank_pos
  apply Nat.le_of_mul_le_mul_right _ hN
  calc
    _ ≤ (3*N)^dK * (2*dK*H+1) := cutSlab_pack e hN H u j
    _ ≤ (3*N)^dK * (3^dK*H) := Nat.mul_le_mul_left _ hm
    _ = (3*3)^dK * H * N^dK := by rw [mul_pow,mul_pow]; ring
    _ ≤ 10^dK * H * N^dK := by gcongr; norm_num
    _ = _ := by rw [mul_assoc _ (N^(dK-1)),← pow_succ,Nat.sub_add_cancel hd]

/-- Outside a single boundary layer, all pairs of short shifts preserve
all cuts. The shifted site need not stay in the large cube. -/
theorem cut_shift_error (e : Coordinates K) {N H k : ℕ} (hN : 0 < N)
    (hH : 0 < H) (_hle : H ≤ N) (q : Fin k → LinearCut K) :
    ∃ E : Finset (𝓞 K), (E.card:ℝ) ≤ (k:ℝ) * (10:ℝ)^dK * H * (N:ℝ)^(dK-1) ∧
      ∀ x : 𝓞 K, (∀ j, |(e x j:ℝ)| ≤ N) → x ∉ E →
        ∀ a ∈ cube e H, ∀ b ∈ cube e H,
          ((∀ i, cutAt (q i) (x+a-b)) ↔ (∀ i, cutAt (q i) x)) := by
  have : Nonempty J := Fin.pos_iff_nonempty.mp Module.finrank_pos
  choose j _ hj using fun i => Finset.exists_max_image Finset.univ
    (fun l : J => |(q i).1 (timeBasis e l)|) Finset.univ_nonempty
  let D (i : Fin k) := cutSlab e N H (q i) (j i)
  refine ⟨Finset.univ.biUnion D,?_,?_⟩
  · have hc : (Finset.univ.biUnion D).card ≤ k * 10^dK * H * N^(dK-1) := by
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum
        (fun i _ => cutSlab_count e hN hH (q i) (j i))).trans_eq ?_)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      ring
    exact_mod_cast hc
  · intro x hx hE a ha b hb
    apply forall_congr'
    intro i
    by_contra hn
    exact hE (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,cutSlab_change e (j i)
      (fun l => hj i l (Finset.mem_univ _)) hx ha hb hn⟩)

end SarnakK.PrimeTransfer.MarkWave
