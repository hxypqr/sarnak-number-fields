module

public import SarnakK.MarkWaveCuts

/-!
# Pushing a local cut to the ambient lattice

Multiplication by the complementary integral factor clears the
denominator of the inverse dilation. The cut is real, so multiplying
its threshold by the positive absolute norm is exact. No extra
inequalities or congruence conditions are introduced.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {p : 𝓞 K}

theorem push_cut (hp : p ≠ 0) (a : 𝓞 K) (B : LinearCut K) :
    ∃ C : LinearCut K, ∀ x, cutAt C (a+p*x) ↔ cutAt B x := by
  let m := Ideal.absNorm (Ideal.span {p})
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hp)))
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {p}))
  have hm' : (m:𝓞 K) = p*b := hb
  refine ⟨(B.1.comp (AddMonoidHom.mulLeft b),B.1 (b*a)+m*B.2),?_⟩
  intro x
  change B.1 (b*a) + m * B.2 ≤ B.1 (b * (a+p*x)) ↔ B.2 ≤ B.1 x
  rw [mul_add,← mul_assoc,mul_comm b p,← hm',← nsmul_eq_mul m x,map_add,map_nsmul,
    nsmul_eq_mul,add_le_add_iff_left,mul_le_mul_iff_right₀ hm]

variable {e : Coordinates K} {P : Finset (𝓞 K)} {k N : ℕ}

theorem push_mask (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (d : ↥P) (r : PrimeAlphabet P d) (B : Fin k → LinearCut K) :
    ∃ C : Fin k → LinearCut K, ∀ v : Slice (cubeClasses e P N) d r,
      (∀ i, cutAt (C i) v.val.val) ↔
      ∀ i, cutAt (B i) (sliceShift P (cubePoints e N) d r v) := by
  choose C hC using fun i => push_cut (prime_sign (hp _ d.property)).1
    (rowOrigin (cubePoints e N) d.val r) (B i)
  refine ⟨C,fun v => forall_congr' fun i => ?_⟩
  have h := hC i (sliceShift P (cubePoints e N) d r v)
  rwa [slice_recover] at h

theorem row_atom {S : Set (𝓞 K → ℂ)} (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (d : ↥P) (r : PrimeAlphabet P d) {f : Slice (cubeClasses e P N) d r → ℂ}
    (hf : f ∈ cutRows e S k P N d r) :
    ∃ g ∈ S, ∃ C : Fin k → LinearCut K, ∀ v,
      f v = if ∀ i, cutAt (C i) v.val.val then g (sliceShift P (cubePoints e N) d r v) else 0 := by
  obtain ⟨g,⟨b,hb,B,hB⟩,rfl⟩ := hf
  obtain ⟨C,hC⟩ := push_mask (e := e) (N := N) hp d r B
  exact ⟨b,hb,C,fun v => by simp only [Function.comp_apply,hB,hC]⟩

end SarnakK.PrimeTransfer.MarkWave
