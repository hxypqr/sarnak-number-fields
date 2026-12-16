module

public import SarnakK.RaisingBridgeLocalCut
public import SarnakK.OverlapExtract
public import SarnakK.HeckeBridgeCube

/-!
# Counting translated cubes and their prime preimages

The spacing is fixed once for a coordinate system. Each nonempty
overlap occupies at most a constant times (H/Q)^d lattice points.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


structure SlideGeometry (e : Coordinates K) (B : ℝ) (c : ℕ) : Prop where
  pos : 0 < B
  gap : 16 * B < c
  cap : ∀ H : ℕ, ∀ v ∈ cube e H, ∀ φ : K →+* ℂ, ‖φ (v : K)‖ ≤ B * H

theorem slide_geometry (e : Coordinates K) : ∃ B c, SlideGeometry e B c := by
  obtain ⟨B,hB,h⟩ := cube_embedding_cap e
  obtain ⟨c,hc⟩ := exists_nat_gt (16*B)
  exact ⟨B,c,hB,hc,h⟩

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k H c Q : ℕ}
    {z q : 𝓞 K} {F : 𝓞 K → ℂ} {B : ℝ} {Z T : Finset (𝓞 K)}

omit [NumberField K] in
theorem norm_sub_from_common {a b m : ℂ} {D : ℝ}
    (ha : ‖m-a‖ ≤ D) (hb : ‖m-b‖ ≤ D) : ‖a-b‖ ≤ 2*D := by
  rw [show a-b = (m-b)-(m-a) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add hb ha).trans_eq (two_mul D).symm)

theorem SlideGeometry.spacing (g : SlideGeometry e B c) : 0 < c := by
  have := g.pos
  exact Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) g.gap)

theorem SlideGeometry.near (g : SlideGeometry e B c) (h : LocalCut e S k H z F)
    {m : 𝓞 K} (hm : F m ≠ 0) (φ : K →+* ℂ) :
    ‖φ (m : K)-φ (z : K)‖ ≤ B*H := by
  simpa only [RingOfIntegers.coe_eq_algebraMap,map_sub] using
    g.cap H _ (h.support m hm) φ

theorem SlideGeometry.count (g : SlideGeometry e B c) (hh : 0 < H)
    (hs : SeparatedCentres Z (c*H)) (ht : ∀ z ∈ Z, ∀ v ∈ cube e H, z+v ∈ T) :
    Z.card * H^dK ≤ T.card := by
  let f : ↥Z × ↥(cube e H) → ↥T :=
    fun a => ⟨a.1.val+a.2.val,ht _ a.1.property _ a.2.property⟩
  have hinj : Function.Injective f := by
    rintro ⟨x,v⟩ ⟨y,w⟩ he
    have he' : x.val + v.val = y.val + w.val := congrArg Subtype.val he
    have hxy : x = y := by
      apply Subtype.ext
      by_contra hne
      obtain ⟨φ,hφ⟩ := hs _ x.property _ y.property hne
      have hd : x.val-y.val = w.val-v.val := by linear_combination he'
      rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
        ← map_sub,← map_sub,hd,map_sub,map_sub,Nat.cast_mul] at hφ
      have hk := hφ.trans ((norm_sub_le _ _).trans
        (add_le_add (g.cap _ _ w.property φ) (g.cap _ _ v.property φ)))
      have hlo : 2*B < c := by linarith only [g.gap,g.pos]
      linarith only [hk,mul_lt_mul_of_pos_right hlo (Nat.cast_pos.mpr hh)]
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he'))
  simpa only [Fintype.card_prod,Fintype.card_coe,card_cube] using
    Fintype.card_le_of_injective f hinj

theorem SlideGeometry.pull_count (g : SlideGeometry e B c)
    (hq : 0 < Q) (hh : Q ≤ H)
    (hl : ∀ φ : K →+* ℂ, (Q:ℝ)/2 ≤ ‖φ (q : K)‖)
    (h : LocalCut e S k H z F) (T : Finset (𝓞 K)) :
    ((T.filter fun m => F (q*m) ≠ 0).card : ℝ) ≤ ((4*B+1)*((H:ℝ)/Q))^dK := by
  let r := (H:ℝ)/Q
  let n := ⌊4*B*r⌋₊+1
  let U := T.filter fun m => F (q*m) ≠ 0
  have hr : 1 ≤ r := (one_le_div (Nat.cast_pos.mpr hq)).mpr (Nat.cast_le.mpr hh)
  have hB := g.pos
  have hlo : 4*B*r < n := by simpa [n] using Nat.lt_floor_add_one (4*B*r)
  have hup : (n:ℝ) ≤ (4*B+1)*r := by
    rw [show n = ⌊4*B*r⌋₊+1 from rfl,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add (Nat.floor_le (by have : 0 < r := zero_lt_one.trans_le hr; positivity)) hr
  have hsmall (D) (hd : D ⊆ U) (hs : SeparatedCentres D n) :
      (∑ _m ∈ D, (1:ℝ)) ≤ 1 := by
    suffices D.card ≤ 1 by simpa using this
    apply Finset.card_le_one.mpr
    intro m hm a ha
    by_contra hne
    obtain ⟨φ,hφ⟩ := hs m hm a ha hne
    have hm' := g.near h (Finset.mem_filter.mp (hd hm)).2 φ
    have ha' := g.near h (Finset.mem_filter.mp (hd ha)).2 φ
    rw [norm_sub_rev] at hm' ha'
    have hb := norm_sub_from_common hm' ha'
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
      map_mul,map_mul,map_mul,map_mul,← mul_sub,norm_mul] at hb
    have hl' := mul_lt_mul_of_pos_left (hlo.trans_le hφ)
      (show 0 < (Q:ℝ)/2 by positivity)
    have hu := (mul_le_mul_of_nonneg_right (hl φ)
      (norm_nonneg (φ (m : K)-φ (a : K)))).trans hb
    have he : (Q:ℝ)/2*(4*B*r) = 2*(B*H) := by unfold r; field_simp; ring
    exact hl'.not_ge (hu.trans_eq he.symm)
  have hsum := sum_by_spacing e (show 0 < n by unfold n; omega) hsmall
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hsum.trans
    ((mul_one _).trans_le (pow_le_pow_left₀ (Nat.cast_nonneg _) hup dK))

end SarnakK.PrimeTransfer
