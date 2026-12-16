module

public import SarnakK.HeckeBridgeCube
public import SarnakK.BallEnclosure

/-!
# A uniform diameter for prime-row displacements

If the upper side is n times h and the prime has size at least n/2
at every embedding, a difference on the same residue row has quotient
in a fixed enlargement of the lower cube. The enlargement is uniform
in n, h and the prime.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem coordinates_cap (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 ≤ R → ∀ x : 𝓞 K,
      (∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ R) → x ∈ centredBox e (C*R) := by
  let u : 𝓞 K →+ (Fin dK → ℂ) :=
    { toFun := fun x j => (e x j : ℂ)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let w := ((canonicalEmbedding K).comp (algebraMap (𝓞 K) K)).toAddMonoidHom
  let b := RingOfIntegers.basis K
  let A := (canonicalEmbedding.latticeBasis K).constr ℂ (fun i => u (b i))
  let T := A.toContinuousLinearMap
  have hw (i) : w (b i) = canonicalEmbedding.latticeBasis K i := by
    change canonicalEmbedding K (algebraMap (𝓞 K) K (RingOfIntegers.basis K i)) = _
    rw [canonicalEmbedding.latticeBasis_apply,integralBasis_apply]
  have he (x : 𝓞 K) : T (canonicalEmbedding K (x : K)) = fun i => (e x i : ℂ) := by
    change A (w x) = u x
    rw [← b.sum_repr x]
    simp only [map_sum,map_zsmul,hw,A,Module.Basis.constr_basis]
  refine ⟨‖T‖ + 1,by positivity,?_⟩
  intro R hR x hx
  have hnorm : ‖canonicalEmbedding K (x : K)‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr hx
  have hc := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  rw [he] at hc
  rw [mem_centredBox]
  intro i
  refine (Nat.le_floor_iff (by positivity : 0 ≤ (‖T‖+1)*R)).mpr ?_
  have hi := (norm_le_pi_norm (fun i => (e x i : ℂ)) i).trans hc
  rw [Complex.norm_intCast] at hi
  simpa using hi.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)) hR)

theorem row_diameter (e : Coordinates K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {n h : ℕ}, 0 < n → ∀ {p : 𝓞 K}, p ≠ 0 →
    (∀ φ : K →+* ℂ, (n : ℝ) / 2 ≤ ‖φ (p : K)‖) →
    ∀ v w : ↥(cube e (n*h)), p ∣ v.val - w.val →
      quotient p (v.val - w.val) ∈ centredBox e (M*h) := by
  obtain ⟨B,hB,hb⟩ := cube_embedding_cap e
  obtain ⟨C,hC,hc⟩ := coordinates_cap e
  refine ⟨C*(4*B),by positivity,?_⟩
  intro n h hn p hp hφ v w hd
  obtain ⟨t,ht⟩ := hd
  rw [ht,quotient_mul hp,mul_assoc]
  refine hc (by positivity) t (fun φ => ?_)
  have hn' : 0 < (n : ℝ) / 2 := by positivity
  have h₁ := (norm_sub_le (φ (v.val : K)) (φ (w.val : K))).trans
    (add_le_add (hb _ _ v.property φ) (hb _ _ w.property φ))
  have he : φ (v.val : K) - φ (w.val : K) = φ (p : K) * φ (t : K) := by
    rw [← map_sub,← map_mul]
    simp only [RingOfIntegers.coe_eq_algebraMap,← map_sub,← map_mul,ht]
  rw [he,norm_mul,Nat.cast_mul] at h₁
  refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (hφ φ)
    (norm_nonneg _)).trans (h₁.trans (le_of_eq ?_))) hn'
  ring

end SarnakK.PrimeTransfer
