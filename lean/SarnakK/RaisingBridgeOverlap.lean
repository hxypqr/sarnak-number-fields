module

public import SarnakK.RaisingBridgeSpacing
public import SarnakK.RaisingBridgeOpenMark

/-!
# Geometry of the graph attached to ambient words

Edges are ordered pairs of a centre and a large prime. They contain
two different centres and two different labels. At a fixed initial
vertex and a fixed second label the target centre is unique.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Overlap
open scoped ComplexConjugate

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k H c Q : ℕ}
    {A : BallSupply K} {B L X τ : ℝ} {Z T R : Finset (𝓞 K)}

def labelPrime (a : ↥Z × ↥R) : 𝓞 K := a.2.val

def windowPull (T R : Finset (𝓞 K)) (w : 𝓞 K → ℝ) (F : ↥Z → 𝓞 K → ℂ)
    (a : ↥Z × ↥R) (m : ↥T) : ℂ := (w a.2.val : ℂ) * F a.1 (a.2.val*m.val)

variable {w : 𝓞 K → ℝ} {F : ↥Z → 𝓞 K → ℂ}

theorem SlideGeometry.pull_near (g : SlideGeometry e B c)
    (hf : ∀ z, LocalCut e S k H z.val (F z))
    (a : ↥Z × ↥R) (m : ↥T) (hn : windowPull T R w F a m ≠ 0) (φ : K →+* ℂ) :
    ‖φ ((a.2.val*m.val : 𝓞 K) : K) - φ (a.1.val : K)‖ ≤ B*H := by
  exact g.near (hf a.1) (right_ne_zero_of_mul hn) φ

theorem SlideGeometry.unique (g : SlideGeometry e B c) (hQ : 0 < Q)
    (hh : Q ≤ H) (hs : SeparatedCentres Z (c*H))
    (hf : ∀ z, LocalCut e S k H z.val (F z)) (A : BallSupply K) :
    UniqueTargets (windowPull T (A.T Q) w F) labelPrime := by
  have hgap : 4*(2*(Q:ℝ))*(B*H) < ((Q:ℝ)/2)*((c*H:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    have := lt_of_lt_of_le hQ hh
    linarith only [mul_lt_mul_of_pos_right g.gap (show 0 < (Q:ℝ)*H by positivity)]
  refine unique_of_spacing labelPrime (fun a => a.1.val) (fun m => m.val)
    (by positivity) hgap ?_ ?_ ?_ ?_ (g.pull_near hf)
  · exact fun a φ => (scaled_arch_bounds hQ (A.scaled _ _ a.2.property) φ).2
  · exact fun a φ => (scaled_arch_bounds hQ (A.scaled _ _ a.2.property) φ).1
  · exact fun a b hp hz => Prod.ext (Subtype.ext hz) (Subtype.ext hp)
  · exact fun a b => hs _ a.1.property _ b.1.property

theorem SlideGeometry.plain_le (g : SlideGeometry e B c) (hQ : 0 < Q)
    (hh : Q ≤ H) (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1)
    (hf : ∀ z, LocalCut e S k H z.val (F z)) (hw : ∀ q, |w q| ≤ 1)
    (a b : ↥Z × ↥(A.T Q)) :
    ‖plain (windowPull T (A.T Q) w F) (a,b)‖ ≤ ((4*B+1)*((H:ℝ)/Q))^dK := by
  let G (m : 𝓞 K) := if F a.1 (a.2.val*m) ≠ 0 then (1:ℝ) else 0
  have hbound (d : ↥Z × ↥(A.T Q)) (m : ↥T) :
      ‖windowPull T (A.T Q) w F d m‖ ≤ 1 := by
    rw [windowPull,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans ((hf d.1).unit hu _)
  calc
    _ ≤ ∑ m : ↥T, G m.val := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      unfold G
      split
      · rw [norm_mul,Complex.norm_conj]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hbound a m)).trans (hbound b m)
      · rename_i he
        simp [windowPull,not_ne_iff.mp he]
    _ ≤ _ := by
      rw [Finset.sum_coe_sort]
      unfold G
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact g.pull_count hQ hh
        (fun φ => (scaled_arch_bounds hQ (A.scaled _ _ a.2.property) φ).1) (hf a.1) T

theorem SlideGeometry.edge (g : SlideGeometry e B c) (hQ : 0 < Q)
    (hx : 2*(2*(Q:ℝ))*(B*H) < X/L)
    (hz : Z ⊆ annulus K L X) (hf : ∀ z, LocalCut e S k H z.val (F z))
    {a b : ↥Z × ↥(A.T Q)}
    (he : (a,b) ∈ graph (windowPull T (A.T Q) w F) labelPrime τ) :
    a.1.val ≠ b.1.val ∧ a.2.val ≠ b.2.val ∧
    τ ≤ ‖plain (windowPull T (A.T Q) w F) (a,b)‖ ∧
    ∀ φ : K →+* ℂ, ‖φ ((b.2.val*a.1.val : 𝓞 K) : K) -
      φ ((a.2.val*b.1.val : 𝓞 K) : K)‖ ≤ 2*(2*(Q:ℝ))*(B*H) := by
  exact edge_geometry _ labelPrime (fun a => a.1.val) (fun m => m.val)
    (fun a φ => (scaled_arch_bounds hQ (A.scaled _ _ a.2.property) φ).2)
    (fun a φ => hx.trans_le (mem_annulus.mp (hz a.1.property) φ).1)
    (g.pull_near hf) he

end SarnakK.PrimeTransfer
