module

public import SarnakK.DetectKIntegral
public import SarnakK.MarkWaveClipMetric

/-!
# Chain distance in a polynomial chart

Implement the two infima in Definition 3.4 of Leng, Sah and Sawhney
(arXiv 2402.17994v3). The proof of the comparison uses only the
coordinate laws. The chart need not yet be of the second kind.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    (X : PolynomialSpace e) {r s M : ℕ}

def edge (x y : X.G) := min ‖X.coord (x*y⁻¹)‖ ‖X.coord (y*x⁻¹)‖

inductive Chain : X.G → X.G → ℝ → Prop
  | single (x y : X.G) : Chain x y (X.edge x y)
  | join {x y z : X.G} {c d : ℝ} : Chain x y c → Chain y z d → Chain x z (c+d)

def length (x y : X.G) := sInf {c | X.Chain x y c}

def cosetLength (u v : X.G ⧸ X.lattice) :=
  sInf {c | ∃ x y : X.G, (x : X.G ⧸ X.lattice) = u ∧
    (y : X.G ⧸ X.lattice) = v ∧ X.length x y = c}

variable {X}

theorem Chain.nonneg {x y : X.G} {c : ℝ} (h : X.Chain x y c) : 0 ≤ c := by
  induction h with
  | single => exact le_min (norm_nonneg _) (norm_nonneg _)
  | join _ _ hi hj => exact add_nonneg hi hj

theorem Chain.lip {Y : Type} [PseudoMetricSpace Y] {f : X.G → Y} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, dist (f x) (f y) ≤ C * ‖X.coord (x*y⁻¹)‖)
    {x y : X.G} {c : ℝ} (h : X.Chain x y c) : dist (f x) (f y) ≤ C*c := by
  induction h with
  | single x y =>
    rw [edge,mul_min_of_nonneg _ _ hC]
    exact le_min (hf x y) (by rw [dist_comm]; exact hf y x)
  | @join x y z c d _ _ hi hj =>
    rw [mul_add]
    exact (dist_triangle _ (f y) _).trans (add_le_add hi hj)

theorem length_lip {Y : Type} [PseudoMetricSpace Y] {f : X.G → Y} {C : ℝ} (hC : 0 < C)
    (hf : ∀ x y, dist (f x) (f y) ≤ C * ‖X.coord (x*y⁻¹)‖)
    (x y : X.G) : dist (f x) (f y) ≤ C * X.length x y := by
  rw [mul_comm,← div_le_iff₀ hC]
  refine le_csInf ⟨_,Chain.single x y⟩ ?_
  intro c hc
  rw [div_le_iff₀ hC,mul_comm]
  exact Chain.lip hC.le hf hc

def coordGauge (X : PolynomialSpace e) : Gauge X.G where
  size x := ‖X.coord x‖
  nonneg _ := norm_nonneg _

theorem length_upper (X : PolynomialSpace e) (x y : X.G) :
    X.length x y ≤ X.edge x y :=
  csInf_le ⟨0,fun _ hc => Chain.nonneg hc⟩ (Chain.single x y)

theorem length_nonneg (X : PolynomialSpace e) (x y : X.G) : 0 ≤ X.length x y :=
  le_csInf ⟨_,Chain.single x y⟩ (fun _ hc => Chain.nonneg hc)

theorem gauge_le_length (X : PolynomialSpace e) (x y : X.G) :
    X.coordGauge.δ x y ≤ X.length x y := by
  let _ := X.coordGauge.metric
  have h := length_lip (X := X) (f := id) zero_lt_one
    (fun a b => by rw [one_mul]; exact X.coordGauge.delta_le a b) x y
  rwa [one_mul] at h

theorem coord_le_length (A : X.CentralData s M) (hr : Fintype.card X.I ≤ r)
    (x y : X.G) : min 1 ‖X.coord (x*y⁻¹)‖ ≤ (conjugateCost r s M:ℝ) * X.length x y := by
  have h := A.law.metric_lower hr X.coordGauge (fun _ => min_le_right _ _) (x*y⁻¹)
  rw [X.coordGauge.delta_comm,← X.coordGauge.right (x*y⁻¹) 1 y,
    inv_mul_cancel_right,one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (X.gauge_le_length _ _) (Nat.cast_nonneg _))

theorem coset_lip {Y : Type} [PseudoMetricSpace Y] {f : X.G ⧸ X.lattice → Y}
    {C : ℝ} (hC : 0 < C)
    (hf : ∀ x y : X.G, dist (f x) (f y) ≤ C * ‖X.coord (x*y⁻¹)‖)
    (u v : X.G ⧸ X.lattice) : dist (f u) (f v) ≤ C * X.cosetLength u v := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective v
  rw [mul_comm,← div_le_iff₀ hC]
  refine le_csInf ⟨_,x,y,rfl,rfl,rfl⟩ ?_
  rintro _ ⟨a,b,ha,hb,rfl⟩
  rw [div_le_iff₀ hC,mul_comm,← ha,← hb]
  exact length_lip (X := X) (f := fun x : X.G => f x) hC hf a b

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
