module

public import SarnakK.RaisingBridgeEdgeCost

/-!
# An unweighted overlap graph at the marked endpoint

All prime labels in this graph come from the larger window. The
earlier family occurs only in the first moment and a discrepancy
term, where both primes in an overlap are held fixed.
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
local notation "V" => mixedEmbedding.mixedSpace K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {i u k H c : ℕ}
    {A : BallSupply K} {B L X τ : ℝ} {Z T P : Finset (𝓞 K)}
    {F : ↥Z → 𝓞 K → ℂ} {w : ContDiffBump (1 : mixedEmbedding.mixedSpace K)}

def edgeMarkError (T P : Finset (𝓞 K)) (J : ℕ) (x y : 𝓞 K → ℂ) : ℝ :=
  ‖∑ m ∈ T, (orderedMass P J m - 1) * (x m * conj (y m))‖

def totalMarkError (T R P : Finset (𝓞 K)) (J : ℕ) (F : ↥Z → 𝓞 K → ℂ) : ℝ :=
  ∑ q : ↥R, ∑ p : ↥R, ∑ z : ↥Z, ∑ y : ↥Z,
    edgeMarkError T P J (fun m => F z (q.val*m)) (fun m => F y (p.val*m))

theorem totalMarkError_eq (T R P : Finset (𝓞 K)) (J : ℕ) (F : ↥Z → 𝓞 K → ℂ) :
    totalMarkError T R P J F =
      ∑ a, ∑ b, ‖weighted (windowPull T R 1 F) (fun m => ‖orderedMass P J m.val‖) (a,b) -
        plain (windowPull T R 1 F) (a,b)‖ := by
  unfold totalMarkError
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ↥Z)) (t := (Finset.univ : Finset ↥R))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [weighted,plain,windowPull,Pi.one_apply,Complex.ofReal_one,one_mul,
    orderedMass_norm_cast,edgeMarkError,sub_mul,Finset.sum_sub_distrib]
  rw [← Finset.sum_attach T,← Finset.sum_attach T]
  rfl

theorem smoothMark_open_rows (hL : 0 < L) (hp : P ⊆ A.T (2^i)) (hi : i ≠ u)
    (J : ℕ) (hm : 0 < smoothMass A w u)
    (hs : ∀ z, ∀ n ∉ annulus K (2*L) X, F z n = 0) :
    smoothMass A w u * (∑ z : ↥Z, ‖∑ n ∈ annulus K (2*L) X,
        level P (smoothMark A w u) J n * F z n‖) =
      ∑ z : ↥Z, ‖∑ m : ↥(annulus K (4*L) (X/((2^u : ℕ) : ℝ))),
        (‖orderedMass P J m.val‖ : ℂ) * (-(weight .liouville m.val : ℂ)) *
        (∑ q : ↥(A.T (2^u)), (smoothWeight w u q.val : ℂ) * F z (q.val*m.val))‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h := congrArg norm (smoothMark_open hL hp hi J hm (hs z))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hm.le] at h
  refine h.trans (congrArg norm ?_)
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun m _ => by rw [← Finset.sum_attach (A.T (2^u))]; rfl

set_option maxHeartbeats 1600000 in
theorem SlideGeometry.graph_energy (g : SlideGeometry e B c) (hL : 0 < L)
    (hgeom : ∀ z ∈ annulus K L X, ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X)
    (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1)
    (hz : Z ⊆ annulus K L X) (hs : SeparatedCentres Z (c*H))
    (hf : ∀ z, LocalCut e S k H z.val (F z))
    (hp : P ⊆ A.T (2^i)) (hi : i ≠ u) (hh : 2^u ≤ H) (J : ℕ)
    (hm : 0 < smoothMass A w u) (hτ : 0 ≤ τ) :
    let Q : ℕ := 2^u
    let R := A.T Q
    let U := annulus K (4*L) (X/Q)
    let M := ((4*B+1)*((H:ℝ)/Q))^dK
    (smoothMass A w u * (∑ z : ↥Z, ‖∑ n ∈ annulus K (2*L) X,
      level P (smoothMark A w u) J n * F z n‖))^2 ≤
      (∑ m ∈ U, ‖orderedMass P J m‖) *
        (totalMarkError U R P J F + ((Z.card:ℝ)*R.card)*M +
          ((Z.card:ℝ)*R.card*R.card)*τ +
          (graph (windowPull U R 1 F) labelPrime τ).card * M) := by
  intro Q R U M
  have hQ : 0 < Q := by unfold Q; positivity
  have hw (q) : |smoothWeight w u q| ≤ 1 := by
    rw [abs_of_nonneg (smoothWeight_bounds w u q).1]
    exact (smoothWeight_bounds w u q).2
  let W (a : ↥Z × ↥R) := (smoothWeight w u a.2.val : ℂ)
  let v := windowPull U R 1 F
  have he : (fun a m => W a * v a m) = windowPull U R (smoothWeight w u) F := by
    funext a m
    simp [v,W,windowPull]
  have ht : UniqueTargets (fun a m => W a * v a m) labelPrime := by
    rw [he]
    exact g.unique hQ hh hs hf A
  have hb (a) : ‖plain (fun a m => W a * v a m) a‖ ≤ M := by
    rw [he]
    exact g.plain_le hQ hh hu hf hw a.1 a.2
  have hv (a) : ‖W a‖ ≤ 1 := by simpa only [W,Complex.norm_real,Real.norm_eq_abs] using hw a.2.val
  have hl (m : ↥U) : ‖-(weight .liouville m.val : ℂ)‖ ≤ 1 := by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact abs_weight_le_one _ _
  have hB := g.pos
  have h := smooth_energy hv ht (P := R) (fun a => a.2.property)
    (fun m => ‖orderedMass P J m.val‖) _ (fun _ => norm_nonneg _) hl hτ
    (by unfold M; positivity) hb
  rw [smoothMark_open_rows hL hp hi J hm (fun z => (hf z).vanish (hgeom _ (hz z.property))),
    totalMarkError_eq]
  simp only [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul] at h
  rw [← Finset.sum_attach U]
  simp only [v,W,windowPull,Pi.one_apply,Complex.ofReal_one,one_mul] at h
  exact h

end SarnakK.PrimeTransfer
