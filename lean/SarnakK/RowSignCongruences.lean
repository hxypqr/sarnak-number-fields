module

public import SarnakK.RowSignUnique
public import SarnakK.RowSignTransit

/-!
# The triangle and quadrilateral congruences for simultaneous lifting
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

open TwoStep
open ColourMatrix (column)
variable {r d : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "Zr" => (Fin r → ℤ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

variable {e : Coordinates K}

variable {A : Stage e r} {x y z a b c p q : 𝓞 K} {T : ℝ} {k : ℕ}
    {E F : (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ}
    {u v : Fin r → ℤ} {D P : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

variable {x' y' : 𝓞 K} {w : Fin r → ℤ}
    {G : (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ}
    {R : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

/- The same comparison works even for two members above equal
rational colours. This is what lets a vertex make a single choice. -/
set_option maxHeartbeats 900000 in
theorem Link.triangle (H : Link A x a y c E u D T k)
    (H' : Link A x b z c F v P T k) (Hyz : Related A y a z b T k)
    (hab : a*b ≠ 0)
    (hc : A.Clear x (a*b) (transitPrice A.law.scale T k) (k+k+(k+k)))
    (hr : A.Room (a*b) (transitPrice A.law.scale T k) (k+k+(k+k))) :
    PolyLevel e A.d (A.M*c) (Horizontal.pull e a P - Horizontal.pull e b D) := by
  obtain ⟨G,w,R,Hyz⟩ := Hyz
  have h₁ := H.substitute b
  have h₂ := Hyz.substitute c
  have h₃ := H'.substitute a
  rw [mul_comm b c,mul_comm a c] at h₂
  rw [mul_comm b a] at h₃
  obtain ⟨n,hn⟩ := h₁.compose h₂
  have ht := H.control.one
  have hl := mergePrice_ge A.law.pos ht k
  have hm := transitPrice_ge A.law.pos ht k
  obtain ⟨m,he⟩ := (h₃.mono (hl.trans hm) (show k ≤ k+k+(k+k) by omega)).unique
    (hn.mono hm (show k+k ≤ k+k+(k+k) by omega)) hab hc hr
  rw [show Horizontal.pull e a P - Horizontal.pull e b D =
    Horizontal.pull e c R + C n + C m by rw [← he]; abel]
  exact ((Hyz.compare.level.raise c).add (PolyLevel.constant n)).add (PolyLevel.constant m)

set_option maxHeartbeats 1200000 in
theorem Link.quadrilateral (H : Link A x q y p E u D T k)
    (Hx : Link A x a x' c F v P T k)
    (Hy : Link A y a y' c G w R T k) (Hxy : Related A x' p y' q T k)
    (hqa : q*a ≠ 0)
    (hc : A.Clear x (q*a) (transitPrice A.law.scale T k) (k+k+(k+k)))
    (hr : A.Room (q*a) (transitPrice A.law.scale T k) (k+k+(k+k))) :
    PolyLevel e A.d (A.M*c)
      (Horizontal.pull e a D - Horizontal.pull e q P + Horizontal.pull e p R) := by
  obtain ⟨G',w',R',Hxy⟩ := Hxy
  have h₀ := H.substitute a
  have h₁ := Hx.substitute q
  have h₂ := Hxy.substitute c
  have h₃ := Hy.reverse.substitute p
  rw [mul_comm a q] at h₁
  rw [mul_comm q c,mul_comm p c] at h₂
  rw [mul_comm a p] at h₃
  have ht := H.control.one
  have hl := mergePrice_ge A.law.pos ht k
  have hm := transitPrice_ge A.law.pos ht k
  obtain ⟨n,hn⟩ := h₁.compose h₂
  obtain ⟨m,hm'⟩ := hn.compose (h₃.mono hl (Nat.le_add_right _ _))
  obtain ⟨l,he⟩ := (h₀.mono (hl.trans hm) (show k ≤ k+k+(k+k) by omega)).unique hm' hqa hc hr
  have hn' : Horizontal.pull e p (-R) = -Horizontal.pull e p R := by simp [Horizontal.pull]
  rw [hn'] at he
  rw [show Horizontal.pull e a D - Horizontal.pull e q P + Horizontal.pull e p R =
    Horizontal.pull e c R' + C n + C m + C l by rw [← he]; abel]
  exact (((Hxy.compare.level.raise c).add (PolyLevel.constant n)).add
    (PolyLevel.constant m)).add (PolyLevel.constant l)

end SarnakK.SimLift
