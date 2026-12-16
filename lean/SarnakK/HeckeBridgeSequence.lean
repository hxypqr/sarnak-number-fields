module

public import SarnakK.HeckeBridgeMeshIteration

/-!
# Compatible choices for every length jump

The same local laws work at all terminal heights. Recording the
individual step estimates makes it possible to control the growth
of the chosen cutoffs, without imposing bounds on arbitrary witnesses
of a qualitative existence theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def JumpLimits.transfer (p : JumpLimits) (A : BallSupply K) (s : JumpSource A) (L v : ℝ) : Prop :=
  ∀ D t u : ℕ, A.LateRanges D t u →
    ∀ X Z : ℝ, normCeiling K (D*u)^4 ≤ X / ((2^u : ℕ) : ℝ) →
    ∀ B B' : Set Test, p.LayerAllowed s L t X Z B B' →
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    ∀ F ∈ B, v ≤ totalPair P Q 1 F → X ≤ Z ∧ ∃ W ∈ B', p.bias < totalPair P Q 1 W

structure MeshSequence (A : BallSupply K) (e : Coordinates K) (S : Set Test) (L δ : ℝ) where
  s : ℕ → JumpSource A
  v : ℕ → ℝ
  p : ℕ → JumpLimits
  N : ℕ → ℕ
  start : v 0 = δ
  pos : ∀ j, 0 < v j
  next : ∀ j, v (j+1) = min (v j / 2) (p j).bias
  step : ∀ j, (p j).transfer A (s j) (4*L) (v j)
  fit : ∀ {D m t H X h ℓ Y}, JumpSchedule K p N D m t H X h ℓ Y →
    ∀ j < m, (p j).LayerAllowed (s j) (4*L) t ((h j:ℝ)*Y) ((h (j+1):ℝ)*Y)
      (meshStage e S p L Y h j) (meshStage e S p L Y h (j+1))

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {L δ : ℝ} {A : BallSupply K}

theorem mesh_sequence (model : CutModel e S) (apx : ShortCutApproximation e S)
    (A : BallSupply K) (hm : MitsuiBalls K) (hL : 1 < L) (hδ : 0 < δ) :
    Nonempty (MeshSequence A e S L δ) := by
  obtain ⟨s,hs⟩ := mesh_iteration model apx A hm hL
  let R := {x : ℝ // 0 < x}
  choose g hg using fun j (x : R) =>
    A.layer_limits e (show 1 < 4*L by linarith) (s j) x.property
  let v : ℕ → R := Nat.rec (motive := fun _ => R) ⟨δ,hδ⟩ fun j x =>
    ⟨min (x.val / 2) (g j x).bias,lt_min (half_pos x.property) (g j x).gain⟩
  let p (j : ℕ) := g j (v j)
  obtain ⟨N,hN⟩ := hs p
  exact ⟨fun j => s j (p j).steps,fun j => (v j).val,p,N,rfl,fun j => (v j).property,
    fun _ => rfl,fun j => hg j (v j),hN⟩

set_option maxHeartbeats 1100000 in
theorem MeshSequence.run (q : MeshSequence A e S L δ)
    {D t u m H : ℕ} {X Y : ℝ} {h ℓ : ℕ → ℕ}
    (hLate : A.LateRanges D t u) (s : JumpSchedule K q.p q.N D m t H X h ℓ Y)
    (hx : normCeiling K (D*u)^4 ≤ X / ((2^u : ℕ) : ℝ)) :
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    let B := meshStage e S q.p L Y h
    ∀ F ∈ B 0, δ ≤ totalPair P Q 1 F →
      X ≤ (h m:ℝ)*Y ∧ ∃ W ∈ B m, q.v m ≤ totalPair P Q 1 W := by
  intro P Q B F hF hlarge
  suffices hall : ∀ j ≤ m, X ≤ (h j:ℝ)*Y ∧ ∃ W ∈ B j, q.v j ≤ totalPair P Q 1 W from
    hall m le_rfl
  intro j hj
  induction j with
  | zero => exact ⟨s.center.ge,F,hF,q.start.le.trans hlarge⟩
  | succ j ih =>
    obtain ⟨hz,W,hW,hw⟩ := ih (Nat.le_of_succ_le hj)
    have hx' := hx.trans (div_le_div_of_nonneg_right hz (by positivity))
    obtain ⟨hnext,T,hT,ht⟩ := q.step j D t u hLate _ _ hx' _ _ (q.fit s j hj) W hW hw
    exact ⟨hz.trans hnext,T,hT,(q.next j).le.trans ((min_le_right _ _).trans ht.le)⟩

end SarnakK.Hecke
