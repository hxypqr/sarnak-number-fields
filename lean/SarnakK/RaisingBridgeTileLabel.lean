module

public import SarnakK.RaisingBridgeOverlap
public import SarnakK.RaisingBridgeTupleUniform

/-!
# One active centre for each prime on a short lower tile

The length of the lower tile is the primary prime scale. After
multiplication by a secondary prime it remains short compared with
the prescribed spacing between the upper centres.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Ordered
open scoped ComplexConjugate

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k h H c J Q : ℕ}
    {A : BallSupply K} {B L X Y C δ η θ : ℝ} {Z P : Finset (𝓞 K)}
    {F : ↥Z → 𝓞 K → ℂ} {b : 𝓞 K → ℝ}

omit [NumberField K] in
theorem sum_only_one_le {ι : Type} [Fintype ι] (f : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ i, f i ≤ r)
    (hs : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) : (∑ i, f i) ≤ r := by
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hne => by by_contra hj; exact hne (hs j i hj hi))]
    exact hf i
  push Not at h
  simpa only [h,Finset.sum_const_zero] using hr

theorem LocalCut.multiple {z : 𝓞 K} {f : 𝓞 K → ℂ} (hf : LocalCut e S k H z f)
    (ha : AffineStable S) (h : ℕ) (q x : 𝓞 K) :
    (fun v : ↥(cube e h) => f (q*(x+v.val))) ∈ cutWords e S k h := by
  refine ⟨_,(hf.word.precompose ha q (q*x)).neg ha,fun v => ?_⟩
  simp [mul_add]

theorem SlideGeometry.tile_unique (g : SlideGeometry e B c)
    (hQ : 0 < Q) (hH : 0 < H) (hh : Q*h ≤ H)
    (hs : SeparatedCentres Z (c*H)) (hf : ∀ z, LocalCut e S k H z.val (F z))
    {q : 𝓞 K} (hq : q ∈ A.T Q) (x : 𝓞 K) {z y : ↥Z}
    {v w : ↥(cube e h)} (hv : F z (q*(x+v.val)) ≠ 0)
    (hw : F y (q*(x+w.val)) ≠ 0) : z = y := by
  apply Subtype.ext
  by_contra hne
  obtain ⟨φ,hφ⟩ := hs _ z.property _ y.property hne
  have hb := g.pos
  have ht (a : ↥Z) (u : ↥(cube e h)) (hu : F a (q*(x+u.val)) ≠ 0) :
      ‖φ ((q*x : 𝓞 K):K)-φ (a.val:K)‖ ≤ 3*B*H := by
    let f := φ.comp (algebraMap (𝓞 K) K)
    have ha : ‖f (q*(x+u.val))-f a.val‖ ≤ B*H := g.near (hf a) hu φ
    have hm : ‖f (q*u.val)‖ ≤ 2*B*H := by
      rw [map_mul,norm_mul]
      refine (mul_le_mul (scaled_arch_bounds hQ (A.scaled _ _ hq) φ).2
        (g.cap h _ u.property φ) (norm_nonneg _) (by positivity)).trans ?_
      have hc : (Q:ℝ)*h ≤ H := by exact_mod_cast hh
      linarith only [mul_le_mul_of_nonneg_left hc hb.le]
    change ‖f (q*x)-f a.val‖ ≤ _
    rw [show f (q*x)-f a.val = (f (q*(x+u.val))-f a.val)-f (q*u.val) by
      rw [mul_add,map_add]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add ha hm).trans_eq (by ring))
  rw [Nat.cast_mul] at hφ
  have hle := hφ.trans (norm_sub_from_common (ht z v hv) (ht y w hw))
  linarith only [hle,mul_lt_mul_of_pos_right g.gap (Nat.cast_pos.mpr hH),
    mul_pos hb (Nat.cast_pos.mpr hH)]

theorem SlideGeometry.tile_error (g : SlideGeometry e B c) (ha : AffineStable S)
    (hQ : 0 < Q) (hH : 0 < H) (hh : Q*h ≤ H)
    (hs : SeparatedCentres Z (c*H)) (hf : ∀ z, LocalCut e S k H z.val (F z))
    (hb : LocalEnvelope e S k h P J b) {q p : 𝓞 K} (hq : q ∈ A.T Q) (hp : p ∈ A.T Q)
    (x : 𝓞 K) :
    (∑ z, ∑ y, ‖∑ v : ↥(cube e h), (orderedMass P J (x+v.val)-1) *
      (F z (q*(x+v.val)) * conj (F y (p*(x+v.val))))‖) ≤ b x := by
  let f (a : ↥Z × ↥Z) (v : ↥(cube e h)) := (orderedMass P J (x+v.val)-1) *
    (F a.1 (q*(x+v.val)) * conj (F a.2 (p*(x+v.val))))
  change (∑ z, ∑ y, ‖∑ v, f (z,y) v‖) ≤ _
  rw [← Fintype.sum_prod_type (fun a => ‖∑ v, f a v‖)]
  refine sum_only_one_le _ (hb.1 x)
    (fun a => hb.2 x _ ((hf a.1).multiple ha h q x) _ ((hf a.2).multiple ha h p x)) ?_
  have he (a) (h : ‖∑ v, f a v‖ ≠ 0) : ∃ v, f a v ≠ 0 := by
    by_contra! he
    exact h (by simp [he])
  intro a a' h₁ h₂
  obtain ⟨v,hv⟩ := he a h₁
  obtain ⟨w,hw⟩ := he a' h₂
  simp only [f,ne_eq,mul_eq_zero,map_eq_zero,not_or] at hv hw
  exact Prod.ext (g.tile_unique hQ hH hh hs hf hq x hv.2.1 hw.2.1)
    (g.tile_unique hQ hH hh hs hf hp x hv.2.2 hw.2.2)

end SarnakK.PrimeTransfer
