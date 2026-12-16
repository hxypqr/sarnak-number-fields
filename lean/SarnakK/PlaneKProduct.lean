module

public import SarnakK.PlaneKProductTest
public import SarnakK.RealizeKPhase

/-!
# Closure of bounded filtered nilsequences under multiplication

Both the dimension and the observable complexity of a product are at
most twice the square of the common input budget. An arbitrary cyclic
character is representable at any positive degree.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open scoped Classical BigOperators

variable {r t s D E N : ℕ} {f g : ℤ → ℂ}

def Realized (s D : ℕ) (f : ℤ → ℂ) : Prop :=
  ∃ r ≤ D, ∃ T : Table r s D, ∃ F : T.G → ℂ, T.BoundedTest F ∧
    ∃ a : ℤ → T.G, T.Adapted a ∧ ∀ n, F (a n) = f n

theorem Realized.mono (hf : Realized s D f) (hd : D ≤ E) : Realized s E f := by
  obtain ⟨r,hr,T,F,hF,a,ha,he⟩ := hf
  refine ⟨r,hr.trans hd,T.enlarge hd,F,⟨fun x => ?_,hF.periodic,fun x y => ?_⟩,a,ha,he⟩
  · exact (hF.bound x).trans (Nat.cast_le.mpr hd)
  exact (hF.lip x y).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (norm_nonneg _))

theorem Realized.mul (hf : Realized s D f) (hg : Realized s D g) :
    Realized s (2*D^2) (fun n => f n * g n) := by
  have h₀ : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have hd : D ≤ 2*D^2 := by omega
  obtain ⟨r,hr,A,F,hF,a,ha,he⟩ := hf
  obtain ⟨t,ht,B,J,hJ,b,hb,hj⟩ := hg
  refine ⟨r+t,by omega,(Table.Joint.table A B).enlarge hd,_,
    Table.Joint.test A B hF hJ hd le_rfl,_,Table.Joint.adapted A B ha hb,fun n => ?_⟩
  exact congrArg₂ (· * ·) (he n) (hj n)

theorem Realized.character [NeZero N] (hs : 0 < s) (hd : 8 ≤ D)
    (χ : AddChar (ZMod N) ℂ) : Realized s D (fun n => χ (n:ZMod N)) := by
  obtain ⟨v,hv⟩ := Torus.cyclic_phase χ
  exact ⟨1,by omega,Torus.table _ hs (by omega),Torus.test,Torus.phase_test hs hd,
    Torus.linear v,Torus.adapted v hs (by omega),hv⟩

end SarnakK.Hecke.CoordinateInverse
