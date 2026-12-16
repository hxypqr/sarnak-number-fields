module

public import SarnakK.HeckeBridgeJetConstants

/-!
# Removing the leading homogeneous component without changing the prime sample
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
open Interpolation Malcev Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s i h j N W q T C B Y u : ℕ} {ρ : ℝ} {P : Finset (𝓞 K)}
    {A : Type} [AddCommGroup A]

namespace Jet
variable {J : Jet e s A} {x y a z : A} {r V k : ℕ}

variable {M : ∀ d : ↥P, PrimeAlphabet P d → A →+ A}
    {E : Finset (↥P)}

theorem remove (ha : J.Action P N h C M)
    (hs : J.Small N Y a) (hz : J.Rational Y.factorial z)
    {d : ↥P} {b : PrimeAlphabet P d} {u w : A}
    (hu : J.Small h W u) (hw : J.Rational q w) (he : M d b x = u+w) :
    J.Small h (W+C*Y) (u-M d b a) ∧ J.Rational (q*(C*Y.factorial)) (w-M d b z) ∧
      M d b (x-(a+z)) = (u-M d b a) + (w-M d b z) := by
  refine ⟨hu.sub (ha.smooth d b _ _ hs),hw.sub (ha.rational d b _ _ hz),?_⟩
  rw [map_sub,he,map_add,add_sub_add_comm]

theorem Hits.remove (he : J.Hits M h W q x E) (ha : J.Action P N h C M)
    (hs : J.Small N Y a) (hz : J.Rational Y.factorial z) :
    J.Hits M h (W+C*Y) (q*(C*Y.factorial)) (x-(a+z)) E := by
  intro d hd
  obtain ⟨b,u,w,hu,hw,h⟩ := he d hd
  exact ⟨b,_,_,Jet.remove ha hs hz hu hw h⟩

def Matches.restore (ha : J.Action P N h C M)
    (hs : J.Small N Y a) (hz : J.Rational Y.factorial z)
    (m : J.Matches M (x-(a+z)) N h (W+C*Y) (q*(C*Y.factorial)) V)
    (hv : Y+V ≤ B) (hd : Y.factorial*V.factorial ≤ B) :
    J.Matches M x N h W q B where
  I := m.I
  card := m.card.trans ((Nat.le_add_left _ _).trans hv)
  right i := z + m.right i
  small i := by
    have h : x - (z + m.right i) = a + (x-(a+z)-m.right i) := by abel
    rw [h]
    exact (hs.add (m.small i)).mono hv
  rat i := (hz.add (m.rat i)).enlarge (Nat.dvd_factorial
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hd)
  cover := by
    intro d b u w hu hw h
    obtain ⟨h₁,h₂,h₃⟩ := remove ha hs hz hu hw h
    obtain ⟨i,hi⟩ := m.cover d b _ _ h₁ h₂ h₃
    exact ⟨i,by rw [map_add,hi,add_sub_cancel]⟩

end Jet
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
