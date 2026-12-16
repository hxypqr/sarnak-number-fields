module

public import SarnakK.HeckeBridgeModels

/-!
# Polynomial trajectories on the full integral lattice

Products of d affine coordinates include all monomials of total
degree at most d. The extra constant coordinate allows shorter
monomials. This choice of terms is stable under every integral
affine map, including singular maps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}

namespace Terms

def monomials (e : Coordinates K) (d : ℕ) := (affineTerms e).powers d

theorem Spans.raise {d D : ℕ} {f : 𝓞 K → ℝ} (hf : (monomials e d).Spans f)
    (h : d ≤ D) : (monomials e D).Spans f := by
  induction h with
  | refl => exact hf
  | step _ ih =>
    have hc : (affineTerms e).Spans (fun _ => (1:ℝ)) := by simpa using affine_spans e 0 1
    simpa only [monomials,powers,mul_one] using ih.mul hc

theorem affine_precompose (e : Coordinates K) (p : 𝓞 K →+ 𝓞 K) (a : 𝓞 K)
    (i : (affineTerms e).index) :
    (affineTerms e).Spans (fun x => ((affineTerms e).value i (a+p x):ℝ)) := by
  rcases i with _|j
  · simpa [affineTerms] using affine_spans e 0 1
  let q : 𝓞 K →+ ℤ := {
    toFun := fun x => e (p x) j
    map_zero' := by simp
    map_add' := by simp }
  simpa [affineTerms,q] using affine_spans e q (e a j)

theorem monomial_precompose (e : Coordinates K) (d : ℕ) (p : 𝓞 K →+ 𝓞 K) (a : 𝓞 K)
    (i : (monomials e d).index) :
    (monomials e d).Spans (fun x => ((monomials e d).value i (a+p x):ℝ)) := by
  induction d with
  | zero => simpa [monomials,powers,constant] using spans_const e 1
  | succ d ih =>
    obtain ⟨j,k⟩ := i
    simpa only [monomials,powers,product,Int.cast_mul] using
      (ih j).mul (affine_precompose e p a k)

theorem Spans.affine {d : ℕ} {f : 𝓞 K → ℝ} (hf : (monomials e d).Spans f)
    (p : 𝓞 K →+ 𝓞 K) (a : 𝓞 K) : (monomials e d).Spans (fun x => f (a+p x)) := by
  obtain ⟨c,rfl⟩ := hf
  exact (monomials e d).linear_combination c
    (fun i x => ((monomials e d).value i (a+p x):ℝ)) (monomial_precompose e d p a)

end Terms

def LatticeTrajectory (e : Coordinates K) (d : ℕ) {r : ℕ} (x : 𝓞 K → Space r) : Prop :=
  InTerms (Terms.monomials e d) x

theorem LatticeTrajectory.affine {r d : ℕ} {x : 𝓞 K → Space r}
    (h : LatticeTrajectory e d x) (p : 𝓞 K →+ 𝓞 K) (a : 𝓞 K) :
    LatticeTrajectory e d (fun v => x (a+p v)) :=
  fun i => (h i).affine p a

theorem Trajectory.lattice {r d : ℕ} {x : ℤ → Space r} (h : Trajectory d x)
    (e : Coordinates K) (q : 𝓞 K →+ ℤ) (z : ℤ) :
    LatticeTrajectory e d (fun v => x (z+q v)) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  simp only [ha]
  exact (Terms.monomials e d).linear_combination a (fun j v => ((z+q v:ℤ):ℝ)^j.val)
    (fun j => Terms.Spans.raise ((Terms.affine_spans e q z).pow j.val) (Nat.le_of_lt_succ j.isLt))

end SarnakK.Malcev
