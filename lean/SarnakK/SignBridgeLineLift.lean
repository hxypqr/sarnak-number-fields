module

public import SarnakK.SignBridgeCapture
public import SarnakK.SignBridgeSliceLift

/-!
# Rational multiples of a prime direction capture every residue slice
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def line {G : Type} [AddCommGroup G] {k : ℕ} (hk : 0 < k) (a : G) : Law G :=
  ⟨Fin k,inferInstance,⟨⟨0,hk⟩⟩,fun t => t.val • a⟩

def period (N : ℕ) := 4*(2*N)

def lineMod (N : ℕ) {k : ℕ} (hk : 0 < k) (a : 𝓞 K) :=
  line hk (reduceMod K (period N) a)

variable {e : Coordinates K} {p : 𝓞 K} {j P D N k : ℕ}

theorem slide_box (x : 𝓞 K) (hx : x ∈ cube e N) {a : 𝓞 K}
    (ha : ∀ i, 2*(e a i).natAbs ≤ N) :
    x + offset e (N/2) - a ∈ cube e (2*N) := by
  rw [mem_cube_coords]
  intro i
  rw [map_sub,map_add,Pi.sub_apply,Pi.add_apply,offset_apply]
  have hh := (mem_cube_coords e _ _).mp hx i
  have ht := ha i
  omega

theorem line_slides (hN : 0 < N) (hD : 4*D ≤ 2*N)
    (a : SectionAt e (principal p) D) (hk : 0 < k)
    (hv : ∀ t : Fin k, ∀ i, 2*(e (t.val • j • p) i).natAbs ≤ N) :
    Sliding (cube e N) (reduceMod K (period N)).toAddMonoidHom (principal p)
      (draw e (show 0 < period N by unfold period; positivity) (principal p))
      (lineMod N hk (j • p)) (net e (2*N) (principal p)).card := by
  have hq : 0 < period N := by unfold period; positivity
  refine sliding_of_anchor (a.anchors hq (show 2*(2*N)+4*D ≤ period N by unfold period; omega))
    (fun t : Fin k => t.val • j • p) ?_ ?_ (offset e (N/2)) (fun t x hx => slide_box x hx (hv t))
  · intro i
    exact map_nsmul (reduceMod K (period N)) _ _
  · intro i
    have hz : principal p p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_nsmul,map_nsmul,hz,smul_zero,smul_zero]

set_option maxHeartbeats 800000 in
theorem line_lift (hN : 0 < N) (hD : 4*D ≤ 2*N) (hP : 0 < P)
    (hp : 3/4 * (P:ℝ)^dK ≤ Ideal.absNorm (Ideal.span {p}))
    [Fintype (LatticeClass p)] [Fintype (ModRing K (period N))]
    (a : SectionAt e (principal p) D) (hk : 0 < k)
    (hv : ∀ t : Fin k, ∀ i, 2*(e (t.val • j • p) i).natAbs ≤ N)
    {C : ℝ} (hC : 0 < C) (n : ℕ) (f : 𝓞 K → ℂ)
    (hs : ((N:ℝ)/(C*P))^(dK*(n+2)) * sliceAverage (cube e N) p (n+1) f ≤
      restrictedCubeSum (cube e N) (List.replicate (n+1) (Ideal.span {p}).toAddSubgroup) f /
        (Ideal.absNorm (Ideal.span {p}) : ℝ)) :
    sliceAverage (cube e N) p (n+1) f ≤ normalization dK (n+1) (2*C) *
      mixed (List.replicate (n+1) (lineMod N hk (j • p)))
        (extendZero (cube e N) (reduceMod K (period N)).toAddMonoidHom f) := by
  have hc := ideal_quotient_card (Ideal.span {p})
  have hp' : (P:ℝ)^dK ≤ 2 * Fintype.card (LatticeClass p) := by
    rw [hc]
    linarith only [hp,show 0 ≤ (P:ℝ)^dK by positivity]
  rw [← hc] at hs
  have hw := a.step_weight (show 0 < 2*N by omega) hD hp'
  have ht := (line_slides hN hD a hk hv).captures.repeated
    (preservesDiff_cube e (show 2*N ≤ period N by unfold period; omega)) f (n+1)
  have hz : (Fintype.card (ModRing K (period N)):ℝ) = (4 * ((2*N:ℕ):ℝ))^dK := by
    rw [card_modRing,Nat.cast_pow]
    exact congrArg (· ^ dK) (by unfold period; rw [Nat.cast_mul,Nat.cast_ofNat])
  rw [principal_kernel,hz] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (normalization_pos _ _ (by positivity)).le)
  refine normalize dK (n+1) (by positivity) (by positivity) (by positivity) (by positivity)
    (sliceAverage_nonneg _ _ n f) hp' hw ?_
  rw [show ((2*N:ℕ):ℝ)/(2*C*P) = (N:ℝ)/(C*P) by push_cast; field_simp]
  exact hs

end SarnakK.PrimeTransfer.MarkWave.Short
