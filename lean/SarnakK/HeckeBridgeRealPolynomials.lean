module

public import SarnakK.HeckeBridgeOnRays
public import SarnakK.HeckeBridgeExtendTerms

/-!
# Extending integral lattice polynomials to real arguments with a ray degree bound
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

open Malcev OrdinaryLaw

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def OnLines (d : ℕ) (f : V → ℝ) : Prop :=
  ∀ b x : V, ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ t : ℝ, f (b+t•x) = P.eval t

theorem OnLines.const (d : ℕ) (a : ℝ) : OnLines d (fun _ : V => a) :=
  fun _ _ => ⟨C a,by simp,fun _ => by simp⟩

theorem OnLines.mul {f g : V → ℝ} (hf : OnLines d f) (hg : OnLines D g) :
    OnLines (d+D) (fun x => f x * g x) := by
  intro b x
  obtain ⟨P,hp,hP⟩ := hf b x
  obtain ⟨Q,hq,hQ⟩ := hg b x
  refine ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun t => ?_⟩
  simp only [eval_mul,hP,hQ]

theorem OnLines.affine {f : V → ℝ} (hf : OnLines d f) (a : V) (L : V →ₗ[ℝ] V) :
    OnLines d (fun x => f (a+L x)) := by
  intro b x
  obtain ⟨P,hp,hP⟩ := hf (a+L b) (L x)
  exact ⟨P,hp,fun t => by simp only [map_add,map_smul,← add_assoc,hP]⟩

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "W" => (Fin (Module.finrank ℚ K) → ℝ)

def Extends (e : Coordinates K) (d : ℕ) (f : 𝓞 K → ℝ) :=
  ∃ g : W → ℝ, OnLines d g ∧ ∀ x, g (rawTime e x) = f x

theorem extends_affine (e : Coordinates K) (i : (Terms.affineTerms e).index) :
    Extends e 1 (fun x => ((Terms.affineTerms e).value i x:ℝ)) := by
  rcases i with _|i
  · exact ⟨_,OnLines.const _ ((1:ℤ):ℝ),fun _ => rfl⟩
  refine ⟨fun x => x i,?_,fun _ => rfl⟩
  intro b x
  refine ⟨C (b i) + X * C (x i),?_,fun t => by simp; exact mul_comm _ _⟩
  exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))

theorem extends_term (e : Coordinates K) (d : ℕ) (i : (Terms.monomials e d).index) :
    Extends e d (fun x => ((Terms.monomials e d).value i x:ℝ)) := by
  induction d with
  | zero => exact ⟨_,OnLines.const _ ((1:ℤ):ℝ),fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨j,k⟩ := i
    obtain ⟨f,hf,he⟩ := ih j
    obtain ⟨g,hg,he'⟩ := extends_affine e k
    refine ⟨_,hf.mul hg,fun x => ?_⟩
    simp only [he,he',Terms.monomials,Terms.powers,Terms.product,Int.cast_mul]

theorem extends_real {f : 𝓞 K → ℝ} (h : (Terms.monomials e d).Spans f) : Extends e d f := by
  obtain ⟨a,rfl⟩ := h
  choose g hg he using extends_term e d
  refine ⟨fun x => ∑ i, a i*g i x,?_,fun x => by simp only [he,Terms.eval]⟩
  intro b x
  choose P hp hP using fun i => hg i b x
  refine ⟨∑ i, C (a i) * P i,?_,?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
      (by simpa only [natDegree_C,zero_add] using hp i)
  intro t
  simp only [hP,eval_finsetSum,eval_mul,eval_C]

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
