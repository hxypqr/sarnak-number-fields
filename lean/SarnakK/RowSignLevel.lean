module

public import SarnakK.SignBridgeHorizontalDescent

/-!
# Central integral polynomial levels and cancellation of a common modulus
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Horizontal

def PolyLevel (e : Coordinates K) (d : ℕ) (M : 𝓞 K) (D : Poly) : Prop :=
  ∃ U : Poly, U.totalDegree ≤ d ∧ D = pull e M U

variable {e : Coordinates K} {d : ℕ} {M p q : 𝓞 K} {D E : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

theorem PolyLevel.degree (h : PolyLevel e d M D) : D.totalDegree ≤ d := by
  obtain ⟨U,hU,rfl⟩ := h
  exact (pull_degree _ _ _).trans hU

theorem PolyLevel.constant (n : ℤ) : PolyLevel e d M (C n) :=
  ⟨C n,by rw [totalDegree_C]; exact Nat.zero_le _,by simp [pull]⟩

theorem PolyLevel.zero : PolyLevel e d M 0 := ⟨0,by simp,by simp [pull]⟩

theorem PolyLevel.one (h : D.totalDegree ≤ d) : PolyLevel e d 1 D := by
  refine ⟨D,h,?_⟩
  apply ext_real
  intro x
  rw [pull_eval,← Nat.cast_one (R := 𝓞 K),timeMul_natCast]
  simp

theorem PolyLevel.add (h : PolyLevel e d M D) (h' : PolyLevel e d M E) :
    PolyLevel e d M (D + E) := by
  obtain ⟨U,hU,rfl⟩ := h
  obtain ⟨W,hW,rfl⟩ := h'
  exact ⟨U+W,(totalDegree_add _ _).trans (max_le hU hW),by simp [pull]⟩

theorem PolyLevel.neg (h : PolyLevel e d M D) : PolyLevel e d M (-D) := by
  obtain ⟨U,hU,rfl⟩ := h
  exact ⟨-U,by simpa using hU,by simp [pull]⟩

theorem PolyLevel.sub (h : PolyLevel e d M D) (h' : PolyLevel e d M E) :
    PolyLevel e d M (D - E) := by simpa [sub_eq_add_neg] using h.add h'.neg

theorem PolyLevel.substitute (h : PolyLevel e d M D) (a : 𝓞 K) :
    PolyLevel e d M (pull e a D) := by
  obtain ⟨U,hU,rfl⟩ := h
  exact ⟨pull e a U,(pull_degree _ _ _).trans hU,by rw [pull_mul,pull_mul,mul_comm]⟩

theorem PolyLevel.raise (h : PolyLevel e d M D) (a : 𝓞 K) :
    PolyLevel e d (M*a) (pull e a D) := by
  obtain ⟨U,hU,rfl⟩ := h
  exact ⟨U,hU,pull_mul _ _ _ _⟩

/-- One cancels M before applying coprime descent. No relation between
M and the rational prime colours of p and q is required. -/
theorem PolyLevel.descend (h : PolyLevel e d M D) (h' : PolyLevel e d M E) (hM : M ≠ 0)
    (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (hne : rationalBelow p ≠ rationalBelow q)
    {n : ℤ} (he : pull e q D - pull e p E = C n) :
    ∃ U : Poly, PolyLevel e d M U ∧ pull e p U = D := by
  obtain ⟨U,hU,rfl⟩ := h
  obtain ⟨W,_,rfl⟩ := h'
  have hh : pull e q U - pull e p W = C n := by
    apply pull_injective e hM
    have hm (a : 𝓞 K) (T : Poly) : pull e M (pull e a T) = pull e a (pull e M T) := by
      rw [pull_mul,pull_mul,mul_comm]
    rw [show pull e M (pull e q U - pull e p W) =
        pull e M (pull e q U) - pull e M (pull e p W) by simp [pull],
      hm,hm,he]
    simp [pull]
  obtain ⟨T,hT,hT'⟩ := pull_descent_prime e hp hq hne hh
  refine ⟨pull e M T,⟨T,hT.trans hU,rfl⟩,?_⟩
  rw [← hT',pull_mul,pull_mul,mul_comm]

end SarnakK.SimLift
