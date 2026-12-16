module

public import SarnakK.MarkWaveLattice

/-!
# The degree bound on each line in integral coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin dK
variable {p b : 𝓞 K} {d r : ℕ}

def OnRays (d : ℕ) (f : 𝓞 K → ℝ) : Prop :=
  ∀ b x : 𝓞 K, ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧
    ∀ n : ℕ, f (b + n • x) = P.eval (n:ℝ)

namespace Terms
open Polynomial

omit [NumberField K] in
theorem rays_constant (a : ℝ) : OnRays d (fun _ : 𝓞 K => a) :=
  fun _ _ => ⟨C a,by simp,fun _ => by simp⟩

theorem rays_affine (e : Coordinates K) (i : (affineTerms e).index) :
    OnRays 1 (fun x => ((affineTerms e).value i x:ℝ)) := by
  rcases i with _|i
  · exact rays_constant (K := K) ((1:ℤ):ℝ)
  intro b x
  refine ⟨C (e b i:ℝ) + X * C (e x i:ℝ),?_,?_⟩
  · exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  intro n
  simp only [affineTerms,map_add,map_nsmul,Pi.add_apply,Pi.smul_apply,
    eval_add,eval_mul,eval_X,eval_C]
  simp

theorem rays_term (e : Coordinates K) (d : ℕ) (i : (monomials e d).index) :
    OnRays d (fun x => ((monomials e d).value i x:ℝ)) := by
  induction d with
  | zero => exact rays_constant (K := K) ((1:ℤ):ℝ)
  | succ d ih =>
    obtain ⟨j,k⟩ := i
    intro b x
    obtain ⟨P,hp,hP⟩ := ih j b x
    obtain ⟨Q,hq,hQ⟩ := rays_affine e k b x
    refine ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun n => ?_⟩
    rw [eval_mul,← hP,← hQ]
    simp only [monomials,powers,product,Int.cast_mul]

theorem Spans.rays {f : 𝓞 K → ℝ} (h : (monomials e d).Spans f) : OnRays d f := by
  obtain ⟨a,rfl⟩ := h
  intro b x
  choose P hp hP using fun i => rays_term e d i b x
  refine ⟨∑ i, C (a i) * P i,?_,?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
      (by simpa only [natDegree_C,zero_add] using hp i)
  intro n
  simp only [eval,hP,eval_finsetSum,eval_mul,eval_C]

end Terms
end SarnakK.Malcev
