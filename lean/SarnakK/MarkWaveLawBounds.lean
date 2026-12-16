module

public import SarnakK.HeckeBridgeRational
public import SarnakK.RaisingBridgeNilFamily

/-!
# Rational coefficient bounds under coordinate embeddings

Inserting unused variables or specializing variables to zero preserves
the bound for each individual coefficient. Taking one factorial clears
the denominators in all coordinates at once.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open MvPolynomial MarkWave.Lifting
open scoped Classical BigOperators

variable {I J : Type} {f : I → J} {s D : ℕ}

namespace PolySize

theorem project {p : MvPolynomial J ℚ} (h : PolySize s D p) (hf : Function.Injective f) :
    PolySize s D (killCompl hf p) := by
  refine ⟨Finset.sup_le ?_,fun m => ?_,fun m => ?_⟩
  · intro a ha
    have hp : a.mapDomain f ∈ p.support := by
      rwa [mem_support_iff,← coeff_killCompl hf,← mem_support_iff]
    have hh := (le_totalDegree hp).trans h.degree
    rw [Finsupp.sum_mapDomain_index_inj hf] at hh
    exact hh
  · rw [coeff_killCompl]
    exact h.num _
  rw [coeff_killCompl]
  exact h.den _

theorem inject {p : MvPolynomial I ℚ} (h : PolySize s D p) (hf : Function.Injective f)
    (hD : 0 < D) : PolySize s D (rename f p) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.degree,fun a => ?_,fun a => ?_⟩
  · by_cases ha : (rename f p).coeff a = 0
    · simp [ha]
    obtain ⟨m,rfl,_⟩ := coeff_rename_ne_zero _ _ _ ha
    rw [coeff_rename_mapDomain _ hf]
    exact h.num _
  by_cases ha : (rename f p).coeff a = 0
  · rw [ha,Rat.den_zero]; exact hD
  obtain ⟨m,rfl,_⟩ := coeff_rename_ne_zero _ _ _ ha
  rw [coeff_rename_mapDomain _ hf]
  exact h.den _

theorem common {p : MvPolynomial I ℚ} (h : PolySize s D p) : Height D.factorial s p := by
  refine ⟨h.degree,fun m _ => ?_⟩
  let q := p.coeff m
  obtain ⟨a,ha⟩ := Nat.dvd_factorial q.den_pos (h.den m)
  refine ⟨(a:ℤ)*q.num,?_⟩
  have hh : (q.den:ℝ) * algebraMap ℚ ℝ q = q.num := by
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ ℝ) q.den_mul_eq_num
  rw [ha,Nat.cast_mul,mul_comm (q.den:ℝ),mul_assoc,Int.cast_mul,Int.cast_natCast]
  exact congrArg (fun t : ℝ => (a:ℝ)*t) hh

end PolySize

theorem MarkWave.eval_project (hf : Function.Injective f) (p : MvPolynomial J ℚ)
    {x : I → ℝ} {y : J → ℝ} (hx : ∀ i, y (f i) = x i) (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    (killCompl hf p).eval₂ (algebraMap ℚ ℝ) x = p.eval₂ (algebraMap ℚ ℝ) y := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [killCompl_C,eval₂_C,eval₂_C]
  | add p q hp hq => rw [map_add,eval₂_add,eval₂_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,eval₂_mul,eval₂_mul,hp,eval₂_X,killCompl,aeval_X]
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      rw [dite_eq_left (show f i ∈ Set.range f from ⟨i,rfl⟩),Equiv.ofInjective_symm_apply,
        eval₂_X,hx]
    rw [dite_eq_right hj,eval₂_zero,hy j hj]

end SarnakK.PrimeTransfer
