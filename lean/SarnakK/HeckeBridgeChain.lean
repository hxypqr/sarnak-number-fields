module

public import SarnakK.HeckeBridgeSteps

/-!
# A common sequence of thresholds for all finite strings of jumps

The small ball and both cost bounds can change at each step, and
can depend on the current bias. The two later intervals and the
number of transitions are chosen after the thresholds.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

structure JumpSource (A : BallSupply K) where
  H : BallSupply K
  sub : H.r ≤ A.r
  c : ℝ
  G : ℝ
  cost : 0 ≤ c
  bound : 0 ≤ G

structure JumpLimits where
  width : ℕ
  cutoff : ℕ
  steps : ℕ
  Y : ℝ
  η : ℝ
  error : ℝ
  bias : ℝ
  wide : 1 < width
  pos : 0 < Y
  disc : 0 < η
  small : 0 < error
  gain : 0 < bias

def JumpLimits.Allowed (p : JumpLimits) {A : BallSupply K} (s : JumpSource A)
    (L : ℝ) (t : ℕ) (X Z : ℝ) (B B' : Set Test) : Prop :=
  ∃ n b ℓ : ℕ, p.cutoff ≤ n ∧ p.width*n ≤ b ∧ 2*ℓ ≤ n ∧ b ≤ t ∧ X ≤ Z ∧
    p.Y ≤ X / ((2^b : ℕ) : ℝ) ∧
    s.H.Dictionary (annulus K (2*L) X) (Finset.Ico (n-ℓ) b) B p.η ∧
    s.H.Dictionary (annulus K (2*L) Z) (Finset.Ico (n-ℓ) b) B' p.η ∧
    (∀ W ∈ B', -W ∈ B') ∧
    (∀ i ∈ Finset.Ico n b, s.H.LiftPass B B' i ℓ p.steps s.c s.G p.error)

variable (A : BallSupply K)

theorem BallSupply.step_limits (e : Coordinates K) {L : ℝ} (hL : 1 < L)
    (s : JumpSource A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : JumpLimits, ∀ D t u : ℕ, A.LateRanges D t u →
    ∀ X Z : ℝ, normCeiling K (D*u)^4 ≤ X / ((2^u : ℕ) : ℝ) →
    ∀ B B' : Set Test, p.Allowed s L t X Z B B' →
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    ∀ F ∈ B, δ ≤ totalPair P Q 1 F → X ≤ Z ∧ ∃ W ∈ B', p.bias < totalPair P Q 1 W := by
  obtain ⟨w,N,m,hw,Y,η,r,v,hY,hη,hr,hv,h⟩ := A.jump_step s.H s.sub e hL hδ s.cost s.bound
  refine ⟨⟨w,N,m,Y,η,r,v,hw,hY,hη,hr,hv⟩,?_⟩
  intro D t u hLate X Z hceil B B' hstep P Q F hF hδ'
  obtain ⟨n,b,ℓ,hn,hb,hℓ,ht,hZ,hX,hB,hB',hneg,hl⟩ := hstep
  have hbu := ht.trans ((Nat.le_mul_of_pos_left t hLate.wide.le).trans hLate.separated)
  have hx : 0 < X := by
    have hp : 0 < X / ((2^b : ℕ) : ℝ) := hY.trans_le hX
    simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < ((2^b : ℕ) : ℝ))).mp hp
  have hm := hceil.trans (div_le_div_of_nonneg_left hx.le
    (by positivity : 0 < ((2^b : ℕ) : ℝ))
    (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hbu)))
  exact ⟨hZ,h D n b ℓ t u hLate hn hb hℓ ht X Z hZ hX hm B B' hB hB' hneg hl F hF hδ'⟩

set_option maxHeartbeats 1000000 in
theorem BallSupply.chain (e : Coordinates K) {L δ : ℝ} (hL : 1 < L) (hδ : 0 < δ)
    (s : ℕ → ℝ → JumpSource A) :
    ∃ v : ℕ → ℝ, ∃ p : ℕ → JumpLimits, v 0 = δ ∧ (∀ k, 0 < v k) ∧
      (∀ k, v (k+1) = min (v k / 2) (p k).bias) ∧
    ∀ D t u : ℕ, A.LateRanges D t u → ∀ X : ℕ → ℝ, ∀ B : ℕ → Set Test,
    normCeiling K (D*u)^4 ≤ X 0 / ((2^u : ℕ) : ℝ) →
    ∀ m : ℕ, (∀ k < m, (p k).Allowed (s k (v k)) L t (X k) (X (k+1)) (B k) (B (k+1))) →
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    ∀ F ∈ B 0, δ ≤ totalPair P Q 1 F → X 0 ≤ X m ∧ ∃ W ∈ B m, v m ≤ totalPair P Q 1 W := by
  let R := {x : ℝ // 0 < x}
  choose g hg using fun k (x : R) => A.step_limits e hL (s k x.val) x.property
  let a : ℕ → R := Nat.rec (motive := fun _ => R) ⟨δ,hδ⟩ fun k x =>
    ⟨min (x.val / 2) (g k x).bias,lt_min (half_pos x.property) (g k x).gain⟩
  let v (k : ℕ) := (a k).val
  let p (k : ℕ) := g k (a k)
  have hnext (k : ℕ) : v (k+1) = min (v k / 2) (p k).bias := rfl
  refine ⟨v,p,rfl,fun k => (a k).property,hnext,?_⟩
  intro D t u hLate X B hceil m hstep P Q F hF h
  induction m with
  | zero => exact ⟨le_rfl,F,hF,h⟩
  | succ m ih =>
    obtain ⟨hx,Y,hY,hy⟩ := ih (fun k hk => hstep k (hk.trans (Nat.lt_succ_self _)))
    have hceil' := hceil.trans (div_le_div_of_nonneg_right hx (by positivity))
    obtain ⟨hz,W,hW,hw⟩ := hg m (a m) D t u hLate _ _ hceil' _ _
      (hstep m (Nat.lt_succ_self _)) Y hY hy
    exact ⟨hx.trans hz,W,hW,(hnext m).le.trans ((min_le_right _ _).trans hw.le)⟩

end SarnakK.Hecke
