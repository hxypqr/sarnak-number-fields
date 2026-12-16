module

public import SarnakK.MarkWavePlaneCoordinates
public import SarnakK.MarkWaveGradedMatrix

/-!
# A bounded coordinate system simultaneously adapted to two flags

Coordinates on a rational plane are chosen to respect ambient weights.
A distinguished subset of these coordinates parametrizes the image
under projection onto the first factor.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open Matrix Hecke
open scoped Classical BigOperators

variable {I J H L : Type} [Fintype I] [Fintype J] [Fintype L] {b : ℕ}

structure AdaptedPlane (x : H → I ⊕ J → ℝ) (w : I ⊕ J → ℕ) (b : ℕ) where
  T : Type
  [finite : Fintype T]
  axes : Finset T
  Y : H ≃ (T → ℝ)
  grade : T → ℕ
  inherited : ∀ j, ∃ i, grade j = w i
  P : Matrix (I ⊕ J) T ℚ
  R : Matrix T (I ⊕ J) ℚ
  V : Matrix ↥axes I ℚ
  psize : MatrixSize b P
  rsize : MatrixSize b R
  vsize : MatrixSize b V
  pgraded : GradedMatrix w grade P
  rgraded : GradedMatrix grade w R
  forward : ∀ h, realRows P *ᵥ Y h = x h
  backward : ∀ h, realRows R *ᵥ x h = Y h
  base : ∀ h g, (∀ i ∈ axes, Y h i = Y g i) → x h ∘ Sum.inl = x g ∘ Sum.inl
  read : ∀ h (j : ↥axes), Y h j.val = (realRows V *ᵥ (x h ∘ Sum.inl)) j

attribute [instance] AdaptedPlane.finite

def planeCost (b : ℕ) := matrixCost (basisCost (basisCost b))

theorem planeCost_tower {b : ℕ → ℕ} (h : TowerBound b) : TowerBound (fun n => planeCost (b n)) :=
  matrixCost_tower (basisCost_tower (basisCost_tower h))

theorem le_planeCost (b : ℕ) : b ≤ planeCost b :=
  (le_basisCost _).trans ((le_basisCost _).trans (le_matrixCost _))

variable {x : H → I ⊕ J → ℝ} {w : I ⊕ J → ℕ} {A : Matrix (I ⊕ J) L ℚ}

set_option maxHeartbeats 800000 in
theorem adapted_plane (w : I ⊕ J → ℕ)
    (h : MatrixSize b A) (hi : Fintype.card (I ⊕ J) ≤ b)
    (ha : Function.Injective (realRows A).mulVec)
    (hx : Function.Injective x) (hr : Set.range x = Set.range (realRows A).mulVec) :
    Nonempty (AdaptedPlane x w (planeCost b)) := by
  obtain ⟨C⟩ := ColumnBasis.exists_basis w h hi ha
  let Q : Matrix I ↥C.axes ℚ := C.P.submatrix Sum.inl id
  let v := w ∘ (Subtype.val : ↥C.axes → I ⊕ J)
  have hC : Fintype.card ↥C.axes ≤ b := by rw [Fintype.card_coe]; exact C.axes.card_le_univ.trans hi
  have hQ : MatrixSize (basisCost b) Q := C.size.submatrix _ _
  obtain ⟨D⟩ := DualRows.exists_dual v hQ (hC.trans (le_basisCost _))
  let u := basisCost (basisCost b)
  have hu : 0 < u := (inverseCost_pos _).trans_le
    ((Nat.le_add_left _ _).trans (le_matrixCost _))
  have hbu : b ≤ u := (le_basisCost _).trans (le_basisCost _)
  have hr' : Fintype.card ↥D.rows ≤ u := by
    rw [Fintype.card_coe]
    rw [Fintype.card_sum] at hi
    exact D.rows.card_le_univ.trans (by omega)
  let z := C.coordinates hx hr
  have he (m) : realRows Q *ᵥ z m = x m ∘ Sum.inl := funext fun i =>
    congrFun (C.coordinates_eval hx hr m) (.inl i)
  have hp : MatrixSize u C.P := C.size.mono (le_basisCost _)
  obtain ⟨h₁,h₂⟩ := (D.extra_size hu).change hu D.diag
  have hg : GradedMatrix w v C.P := C.low
  have hplus : GradedMatrix v v (1+D.extra) := fun i j h => (D.low i j h).1
  have hminus : GradedMatrix v v (1-D.extra) := fun i j h => (D.low i j h).2
  let F : ↥C.axes → I ⊕ J := Subtype.val
  let G : ↥D.rows → I := Subtype.val
  refine ⟨⟨↥C.axes,D.axes,z.trans D.adapt,v,fun j => ⟨j.val,rfl⟩,
    C.P*(1-D.extra),(1+D.extra)*extractMatrix F,D.Rᵀ * extractMatrix G,
    hp.mul h₂ (hC.trans hbu),h₁.mul (extract_size F hu) (hC.trans hbu),
    D.bound.transpose.mul (extract_size G hu) hr',hg.mul hminus,hplus.mul (extract_graded F w),
    ?_,?_,?_,?_⟩⟩
  · intro m
    rw [realRows_mul,← Matrix.mulVec_mulVec,Equiv.trans_apply]
    change realRows C.P *ᵥ D.adapt.symm (D.adapt (z m)) = x m
    rw [Equiv.symm_apply_apply]
    exact C.coordinates_eval hx hr m
  · intro m
    rw [realRows_mul,← Matrix.mulVec_mulVec,extract_eval]
    rfl
  · intro m n hm
    rw [← he,← he]
    exact D.adapt_base (z m) (z n) hm
  intro m j
  rw [Equiv.trans_apply,D.adapt_read,D.read,he,realRows_mul,← Matrix.mulVec_mulVec,extract_eval]
  rfl

end SarnakK.PrimeTransfer.MarkWave
