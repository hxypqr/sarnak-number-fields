module

public import SarnakK.RealizeKPairEdge
public import SarnakK.RealizeKPairKernel
public import SarnakK.RaisingBridgeVelocity

/-!
# Logarithmic parametrization of the subgroup plane

The first power coefficient gives a triangular bijection in each
factor. The interpolated logarithm in the central estimate equals
this coefficient on every group element.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D B : ℕ}
    {J : Subgroup (M.G × M.G)}

def logValue (h : NilSize M s D) (x : M.G) : Space p.dim :=
  (PowerFlow.ofPoint h x).velocity

theorem log_injective (h : NilSize M s D) : Function.Injective (logValue h) :=
  fun x y he => (PowerFlow.ofPoint h x).injective (PowerFlow.ofPoint h y) h (congrFun he)

theorem log_surjective (h : NilSize M s D) : Function.Surjective (logValue h) := by
  intro v
  have step (k : ℕ) : ∃ x : M.G, ∀ i : Fin p.dim, i.val < k → logValue h x i = v i := by
    induction k with
    | zero => exact ⟨1,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih
      by_cases hk : k < p.dim
      · let j : Fin p.dim := ⟨k,hk⟩
        let y := M.law.coord.symm
          (Function.update (M.law.coord x) j (M.law.coord x j + (v j-logValue h x j)))
        have he : ∀ i, i < j → M.law.coord y i = M.law.coord x i := by
          intro i hi
          simp [y,hi.ne]
        refine ⟨y,?_⟩
        intro i hi
        rcases lt_or_eq_of_le (show i ≤ j from Nat.le_of_lt_succ hi) with hl|rfl
        · exact ((((PowerFlow.ofPoint h y).before (PowerFlow.ofPoint h x) h j).mpr he) i hl).trans
            (hx i hl)
        have ht := (PowerFlow.ofPoint h y).difference (PowerFlow.ofPoint h x) h j he
        change logValue h y j - logValue h x j = M.law.coord y j - M.law.coord x j at ht
        have hy : M.law.coord y j = M.law.coord x j + (v j-logValue h x j) := by
          simp [y]
        rw [hy] at ht
        linarith
      exact ⟨x,fun i _ => hx i (by have := i.isLt; omega)⟩
  obtain ⟨x,hx⟩ := step p.dim
  exact ⟨x,funext fun i => hx i i.isLt⟩

def logarithm (h : NilSize M s D) : M.G ≃ Space p.dim :=
  Equiv.ofBijective (logValue h) ⟨log_injective h,log_surjective h⟩

theorem log_one (h : NilSize M s D) : logarithm h 1 = 0 :=
  funext fun i => PowerFlow.trivial h (PowerFlow.ofPoint h 1) i

theorem interpolate_log (h : NilSize M s D) (x : M.G) (i : Fin p.dim) :
    blend (s*s) 1 (fun n => M.law.coord (x^n) i) = logarithm h x i := by
  let u := PowerFlow.ofPoint h x
  have hs := ((u.degree i).trans (h.weight i)).trans (Nat.le_mul_of_pos_right s (degree_pos h i))
  exact blend_coeff hs (fun n => by rw [← u.coord,u.nat]) 1

theorem lie_pair (e : Coordinates K) (h : NilSize M s D) (x : M.G × M.G) :
    (square e M s).lieCoord (s*s) x = Sum.elim (logarithm h x.1) (logarithm h x.2) := by
  funext i
  rcases i with i|i
  · exact interpolate_log h x.1 i
  exact interpolate_log h x.2 i

def logPair (h : NilSize M s D) (x : M.G × M.G) :=
  Sum.elim (logarithm h x.1) (logarithm h x.2)

def RationalPlane (h : NilSize M s D) (J : Subgroup (M.G × M.G)) (B : ℕ) : Prop :=
  PlaneHeight B (Set.range fun x : ↥J => logPair h x.val)

theorem rational_plane (h : NilSize M s D)
    (hp : PlaneHeight B (Set.range fun x : ↥J => (square e M s).lieCoord (s*s) x.val)) :
    RationalPlane h J B := by
  simp only [lie_pair e h] at hp
  exact hp

end SarnakK.PrimeTransfer.MarkWave.NilPair
