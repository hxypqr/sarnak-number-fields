module

public import SarnakK.PlaneKLieQuotient
public import SarnakK.DetectKCurve

/-!
# Polynomial logarithms of powers

The bound holds for all polynomial orbits, coordinate by coordinate at
the weight of that coordinate. The weighted degree bound on the change
to exponential coordinates preserves this degree under substitution.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke.CoordinateInverse.Lie.Model
open PrimeTransfer PrimeTransfer.MarkWave PrimeTransfer.PowerPath MvPolynomial
open scoped Classical

variable {T : Series} {d s M : ℕ} (A : Model T d s M)

theorem log_orbit_polynomial (hs : 0 < s) {g : ℤ → A.G} (hg : A.PolynomialOrbit g)
    (i : Fin d) : ∃ P : Polynomial ℝ, P.natDegree ≤ A.B.wt i ∧
      ∀ n : ℤ, A.log (g n) i = P.eval (n:ℝ) := by
  let P := 8+s+1+d+T.height+T.height.factorial+T.cost+2+M
  have he : Room T d s M P := by
    refine ⟨?_,?_,?_,?_,?_,?_,le_trans ?_ (Nat.lt_two_pow_self (n:=P)).le⟩ <;>
      unfold P <;> omega
  have h₁ := he.controls A.B (w:=Sum.elim A.B.wt A.B.wt)
    (by rintro (j|j) <;> exact A.B.pos j) (by simp)
  have h₂ := he.controls A.B A.B.pos (by simp)
  have hh := A.adapted hs h₁ h₂ (he.admissible A.B) (he.final A.B) hg
  have hc (j : Fin d) : ∃ p : Polynomial ℝ, p.natDegree ≤ A.B.wt j ∧
      ∀ n : ℤ, A.coord (g n) j = p.eval (n:ℝ) := by
    obtain ⟨p,hp,h⟩ := hh.degrees 0 (Nat.zero_le _) j
    refine ⟨p,?_,h⟩
    by_cases h₀ : p = 0
    · simp [h₀]
    exact hp h₀
  choose p hp h using hc
  have hx : Family A.B (common T A.B P) 0 A.B.wt X := by
    intro j
    rw [zero_mul]
    exact Fits.var _
  have hd := (first_bound h₂ (he.admissible A.B) hx i).degree
  refine ⟨_,PolynomialSpace.specialize_degree hd hp,fun n => ?_⟩
  have hval : (fun j => (p j).eval (n:ℝ)) = A.coord (g n) := funext fun j => (h j n).symm
  rw [A.log_eq,eval_specialize,hval]
  have ha := first_map T A.B (aeval (A.coord (g n))) (X : Fin d → MvPolynomial (Fin d) ℚ)
  have hev : aeval (R:=ℚ) (A.coord (g n)) ∘ (X : Fin d → MvPolynomial (Fin d) ℚ) =
      A.coord (g n) := by funext j; simp
  rw [hev] at ha
  exact (congrFun ha i).symm

theorem powers_polynomial_orbit (x : A.G) : A.PolynomialOrbit (fun n : ℤ => x^n) := by
  have h₁ (m n : ℤ) : A.differences (fun k : ℤ => x^k) [m] n = x^m := by
    change x^(n+m) * (x^n)⁻¹ = x^m
    rw [add_comm n m,zpow_add,mul_inv_cancel_right]
  have h₂ (l : List ℤ) (hl : 2 ≤ l.length) (n : ℤ) :
      A.differences (fun k : ℤ => x^k) l n = 1 := by
    induction l generalizing n with
    | nil => simp at hl
    | cons m l ih =>
      change A.differences (fun k : ℤ => x^k) l (n+m) *
        (A.differences (fun k : ℤ => x^k) l n)⁻¹ = 1
      by_cases hh : 2 ≤ l.length
      · rw [ih hh,ih hh,mul_inv_cancel]
      have : l.length = 1 := by simp only [List.length_cons] at hl; omega
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp this
      rw [h₁,h₁,mul_inv_cancel]
  intro l n i hi
  have := A.B.pos i
  rw [h₂ l (by omega),A.one,Pi.zero_apply]

theorem log_power_polynomial (hs : 0 < s) (x : A.G) (i : Fin d) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ s ∧ ∀ n : ℕ, A.log (x^n) i = P.eval (n:ℝ) := by
  obtain ⟨P,hp,he⟩ := A.log_orbit_polynomial hs (A.powers_polynomial_orbit x) i
  exact ⟨P,hp.trans (A.B.bound i),fun n => by simpa using he (n:ℤ)⟩

end SarnakK.Hecke.CoordinateInverse.Lie.Model
