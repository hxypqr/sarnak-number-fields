module

public import SarnakK.HeckeBridgeCompose
public import SarnakK.HeckeBridgeSignals

/-!
# Affine pullbacks of polynomial trajectories

Both the shift and the additive character of the integer lattice can
vary freely. The basis of integer terms depends only on the degree and
the fixed coordinate system of the lattice.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {e : Coordinates K}

namespace Terms

local notation "J" => Fin (Module.finrank ℚ K)

def affineTerms (e : Coordinates K) : Terms e where
  index := Option J
  value
    | none, _ => 1
    | some i, x => e x i
  degree := 1
  growth := by
    intro h hh i x hx
    rcases i with _|i
    · simp only [Int.cast_one,norm_one,pow_one]
      exact_mod_cast hh
    rw [mem_cube_coords] at hx
    have h₀ : (0:ℝ) ≤ (e x i:ℝ) := by exact_mod_cast (hx i).1
    have hh' : (e x i:ℝ) ≤ (h:ℝ) := by exact_mod_cast (hx i).2.le
    simpa only [Real.norm_eq_abs,abs_of_nonneg h₀,pow_one] using hh'

theorem affine_spans (e : Coordinates K) (q : 𝓞 K →+ ℤ) (z : ℤ) :
    (affineTerms e).Spans (fun x => ((z + q x:ℤ):ℝ)) := by
  let u (i : J) := e.symm (Pi.single i 1)
  let a : Option J → ℝ
    | none => (z:ℝ)
    | some i => (q (u i):ℝ)
  refine ⟨a,?_⟩
  funext x
  have he : (∑ i, (e x i) • u i) = x := by
    apply e.injective
    funext j
    simp only [map_sum,map_zsmul,Finset.sum_apply,u,AddEquiv.apply_symm_apply,
      Pi.smul_apply,Pi.single_apply,smul_ite,smul_zero]
    simp
  have hq := congrArg q he
  simp only [map_sum,map_zsmul] at hq
  simp only [zsmul_eq_mul] at hq
  rw [← hq]
  simp only [eval,affineTerms,Fintype.sum_option,a,Int.cast_one,mul_one,
    Int.cast_add,Int.cast_sum,Int.cast_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable (P : Terms e)

def powers : ℕ → Terms e
  | 0 => constant e
  | n + 1 => (powers n).product P

theorem Spans.pow {P : Terms e} {f : 𝓞 K → ℝ} (hf : P.Spans f) (n : ℕ) :
    (P.powers n).Spans (fun x => f x^n) := by
  induction n with
  | zero => simpa only [powers,pow_zero] using spans_const e 1
  | succ n ih => simpa only [powers,pow_succ] using ih.mul hf

theorem linear_combination {I : Type} [Fintype I] (a : I → ℝ)
    (f : I → 𝓞 K → ℝ) (hf : ∀ i, P.Spans (f i)) :
    P.Spans (fun x => ∑ i, a i*f i x) := by
  choose b hb using hf
  refine ⟨fun j => ∑ i, a i*b i j,?_⟩
  funext x
  simp only [hb,eval,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem univariate (d : ℕ) :
    ∃ Q : Terms e, ∀ f : 𝓞 K → ℝ, P.Spans f → ∀ a : Fin (d+1) → ℝ,
      Q.Spans (fun x => ∑ i, a i*f x^i.val) := by
  obtain ⟨Q,hQ⟩ := common (fun i : Fin (d+1) => P.powers i.val) Finset.univ
  exact ⟨Q,fun f hf a => Q.linear_combination a (fun i x => f x^i.val)
    (fun i => hQ i (Finset.mem_univ i) _ (hf.pow i.val))⟩

end Terms

theorem trajectory_terms (e : Coordinates K) (d : ℕ) :
    ∃ P : Terms e, ∀ {r : ℕ} {x : ℤ → Space r}, Trajectory d x →
      ∀ (q : 𝓞 K →+ ℤ) (z : ℤ), InTerms P (fun v => x (z+q v)) := by
  obtain ⟨P,hP⟩ := (Terms.affineTerms e).univariate d
  refine ⟨P,?_⟩
  intro r x hx q z i
  obtain ⟨a,ha⟩ := hx i
  simp only [ha]
  exact hP _ (Terms.affine_spans e q z) a

end SarnakK.Malcev
