module

public import SarnakK.DetectKNesting

/-!
# Chain formula for the second-kind metric

The dual metric of a gauge equals the infimum over all walks
with symmetric edge lengths. This also identifies the quotient
distance with the two successive infima in Definition 3.4.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Malcev.Gauge
open scoped Classical

variable {G : Type} [Group G] (A : Gauge G)

def edgeLength (x y : G) := min (A.size (x*y⁻¹)) (A.size (y*x⁻¹))

inductive Walk : G → G → ℝ → Prop
  | stay (x) : Walk x x 0
  | prepend (x) {y z c} : Walk y z c → Walk x z (A.edgeLength x y + c)

def travel (x y : G) := sInf {c | A.Walk x y c}

theorem walk_delta {x y : G} {c : ℝ} (h : A.Walk x y c) : A.δ x y ≤ c := by
  induction h with
  | stay x => exact (A.delta_self x).le
  | @prepend x y z c _ ih =>
    refine (A.delta_triangle x y z).trans (add_le_add ?_ ih)
    exact le_min (A.delta_le x y) ((A.delta_comm x y).le.trans (A.delta_le y x))

theorem delta_travel (x y : G) : A.δ x y ≤ A.travel x y :=
  le_csInf ⟨_,Walk.prepend x (Walk.stay y)⟩ fun _ hc => A.walk_delta hc

theorem travel_upper {x y : G} {c : ℝ} (h : A.Walk x y c) : A.travel x y ≤ c :=
  csInf_le ⟨_,fun _ hc => A.walk_delta hc⟩ h

theorem travel_step (x y z : G) : A.travel x z ≤ A.edgeLength x y + A.travel y z := by
  rw [add_comm,← sub_le_iff_le_add]
  refine le_csInf ⟨_,Walk.prepend y (Walk.stay z)⟩ ?_
  intro c hc
  rw [sub_le_iff_le_add,add_comm]
  exact A.travel_upper (Walk.prepend x hc)

theorem delta_eq_travel (x y : G) : A.δ x y = A.travel x y := by
  apply le_antisymm (A.delta_travel x y)
  have he : A.travel y y = 0 :=
    le_antisymm (A.travel_upper (Walk.stay _)) ((A.delta_self y).symm.le.trans (A.delta_travel _ _))
  have hh (u v : G) : |A.travel u y - A.travel v y| ≤ A.size (u*v⁻¹) := by
    rw [abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add.mpr ((A.travel_step u v y).trans
      (add_le_add (min_le_left _ _) le_rfl)),sub_le_iff_le_add.mpr
      ((A.travel_step v u y).trans (add_le_add (min_le_right _ _) le_rfl))⟩
  have ht := A.le_delta ⟨fun u => A.travel u y,hh⟩ x y
  change |A.travel x y - A.travel y y| ≤ _ at ht
  rw [he,sub_zero] at ht
  exact (le_abs_self _).trans ht

end SarnakK.Malcev.Gauge

namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M) (hg : X.ExactGrid)

theorem quotient_travel (u v : X.G ⧸ X.lattice) :
    A.secondQuotient hg u v =
      sInf {c | ∃ x y : X.G, (x : X.G ⧸ X.lattice) = u ∧
        (y : X.G ⧸ X.lattice) = v ∧ (A.secondGauge hg).travel x y = c} := by
  simp only [secondQuotient,Gauge.delta_eq_travel]

theorem step_travel (x y : X.G) :
    (A.secondGauge hg).edgeLength x y =
      min ‖(A.chart hg).symm (x*y⁻¹)‖ ‖(A.chart hg).symm (y*x⁻¹)‖ := rfl

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
