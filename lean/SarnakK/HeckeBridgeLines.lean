module

public import SarnakK.MarkWaveLattice

/-!
# Polynomial identities extend from any nonzero principal congruence class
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

/-- For uniqueness of continuation it suffices to use natural points of each ray. -/
def AlongLines (f : 𝓞 K → ℝ) : Prop :=
  ∀ b x : 𝓞 K, ∃ P : Polynomial ℝ, ∀ n : ℕ, f (b + n • x) = P.eval (n:ℝ)

theorem AlongLines.unique {f g : 𝓞 K → ℝ} (hf : AlongLines f) (hg : AlongLines g)
    (hp : p ≠ 0) (he : ∀ t, f (b+p*t) = g (b+p*t)) : f = g := by
  let I := Ideal.span ({p} : Set (𝓞 K))
  let D := Ideal.absNorm I
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hp
  have hd : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hd' : p ∣ (D:𝓞 K) := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  obtain ⟨a,ha⟩ := hd'
  funext x
  obtain ⟨P,hP⟩ := hf b (x-b)
  obtain ⟨Q,hQ⟩ := hg b (x-b)
  have hi : Function.Injective (fun n : ℕ => ((D*n:ℕ):ℝ)) := by
    intro m n hh
    simp only [Nat.cast_mul] at hh
    exact Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hd hh)
  have h : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hi).mono ?_
    rintro _ ⟨n,rfl⟩
    change P.eval ((D*n:ℕ):ℝ) = Q.eval ((D*n:ℕ):ℝ)
    rw [← hP,← hQ,nsmul_eq_mul,Nat.cast_mul,ha,mul_assoc,mul_assoc]
    exact he _
  have hu := (hP 1).trans (h ▸ (hQ 1).symm)
  simpa only [one_smul,add_sub_cancel] using hu

namespace Terms

omit [NumberField K] in
theorem along_constant (a : ℝ) : AlongLines (fun _ : 𝓞 K => a) := by
  exact fun _ _ => ⟨Polynomial.C a,fun _ => by simp⟩

theorem along_affine (e : Coordinates K) (i : (affineTerms e).index) :
    AlongLines (fun x => ((affineTerms e).value i x:ℝ)) := by
  rcases i with _|i
  · exact along_constant (K := K) ((1:ℤ):ℝ)
  intro b x
  refine ⟨Polynomial.C (e b i:ℝ) + Polynomial.X * Polynomial.C (e x i:ℝ),?_⟩
  intro n
  simp only [affineTerms,map_add,map_nsmul,Pi.add_apply,Pi.smul_apply,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  simp

theorem along_term (e : Coordinates K) (d : ℕ) (i : (monomials e d).index) :
    AlongLines (fun x => ((monomials e d).value i x:ℝ)) := by
  induction d with
  | zero => exact along_constant (K := K) ((1:ℤ):ℝ)
  | succ d ih =>
    obtain ⟨j,k⟩ := i
    intro b x
    obtain ⟨P,hP⟩ := ih j b x
    obtain ⟨Q,hQ⟩ := along_affine e k b x
    refine ⟨P*Q,fun n => ?_⟩
    rw [Polynomial.eval_mul,← hP,← hQ]
    simp only [monomials,powers,product,Int.cast_mul]

theorem Spans.along {f : 𝓞 K → ℝ} (h : (monomials e d).Spans f) : AlongLines f := by
  obtain ⟨a,rfl⟩ := h
  intro b x
  choose P hP using fun i => along_term e d i b x
  refine ⟨∑ i, Polynomial.C (a i) * P i,?_⟩
  intro n
  simp only [eval,hP,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]

end Terms
end SarnakK.Malcev
