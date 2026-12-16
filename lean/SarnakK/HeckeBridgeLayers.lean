module

public import SarnakK.HeckeBridgeChain

/-!
# A chain whose prime supply can depend on the number of returns

The energy bound fixes the number of returns. Only then are the
subwindow and cost bounds required. This lets the subwindow shrink
when more intermediate layers are needed.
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

def JumpLimits.LayerAllowed (p : JumpLimits) {A : BallSupply K} (s : JumpSource A)
    (L : ℝ) (t : ℕ) (X Z : ℝ) (B B' : Set Test) : Prop :=
  ∃ n b ℓ : ℕ, ∃ W : Set Test, p.cutoff ≤ n ∧ p.width*n ≤ b ∧ 2*ℓ ≤ n ∧ b ≤ t ∧ X ≤ Z ∧
    p.Y ≤ X / ((2^b : ℕ) : ℝ) ∧
    s.H.Dictionary (annulus K (2*L) X) (Finset.Ico (n-ℓ) b) W p.η ∧
    s.H.Dictionary (annulus K (2*L) Z) (Finset.Ico (n-ℓ) b) B' p.η ∧
    (∀ W ∈ B', -W ∈ B') ∧
    (∀ i ∈ Finset.Ico n b, s.H.LayerPass B W B' i ℓ p.steps s.c s.G p.error)

theorem JumpLimits.Allowed.layer {p : JumpLimits} {A : BallSupply K}
    {s : JumpSource A} {L : ℝ} {t : ℕ} {X Z : ℝ} {B B' : Set Test}
    (h : p.Allowed s L t X Z B B') : p.LayerAllowed s L t X Z B B' := by
  obtain ⟨n,b,ℓ,hn,hb,hℓ,ht,hZ,hX,hB,hB',hneg,hl⟩ := h
  exact ⟨n,b,ℓ,B,hn,hb,hℓ,ht,hZ,hX,hB,hB',hneg,fun i hi => (hl i hi).layer⟩

variable (A : BallSupply K)

theorem BallSupply.layer_limits (e : Coordinates K) {L : ℝ} (hL : 1 < L)
    (s : ℕ → JumpSource A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : JumpLimits, ∀ D t u : ℕ, A.LateRanges D t u →
    ∀ X Z : ℝ, normCeiling K (D*u)^4 ≤ X / ((2^u : ℕ) : ℝ) →
    ∀ B B' : Set Test, p.LayerAllowed (s p.steps) L t X Z B B' →
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    ∀ F ∈ B, δ ≤ totalPair P Q 1 F → X ≤ Z ∧ ∃ W ∈ B', p.bias < totalPair P Q 1 W := by
  obtain ⟨m,hstep⟩ := A.layer_step e hL hδ
  obtain ⟨w,N,hw,Y,η,r,v,hY,hη,hr,hv,h⟩ := hstep (s m).H (s m).sub (s m).c
    (s m).G (s m).cost (s m).bound
  refine ⟨⟨w,N,m,Y,η,r,v,hw,hY,hη,hr,hv⟩,?_⟩
  intro D t u hLate X Z hceil B B' hstep P Q F hF hδ'
  obtain ⟨n,b,ℓ,W,hn,hb,hℓ,ht,hZ,hX,hB,hB',hneg,hl⟩ := hstep
  have hbu := ht.trans ((Nat.le_mul_of_pos_left t hLate.wide.le).trans hLate.separated)
  have hx : 0 < X := by
    have hp : 0 < X / ((2^b : ℕ) : ℝ) := hY.trans_le hX
    simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < ((2^b : ℕ) : ℝ))).mp hp
  have hm := hceil.trans (div_le_div_of_nonneg_left hx.le
    (by positivity : 0 < ((2^b : ℕ) : ℝ))
    (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hbu)))
  exact ⟨hZ,h D n b ℓ t u hLate hn hb hℓ ht X Z hZ hX hm B W B' hB hB' hneg hl F hF hδ'⟩

set_option maxHeartbeats 1000000 in
theorem BallSupply.layer_chain (e : Coordinates K) {L δ : ℝ} (hL : 1 < L) (hδ : 0 < δ)
    (s : ℕ → ℝ → ℕ → JumpSource A) :
    ∃ v : ℕ → ℝ, ∃ p : ℕ → JumpLimits, v 0 = δ ∧ (∀ k, 0 < v k) ∧
      (∀ k, v (k+1) = min (v k / 2) (p k).bias) ∧
    ∀ D t u : ℕ, A.LateRanges D t u → ∀ X : ℕ → ℝ, ∀ B : ℕ → Set Test,
    normCeiling K (D*u)^4 ≤ X 0 / ((2^u : ℕ) : ℝ) →
    ∀ m : ℕ, (∀ k < m, (p k).LayerAllowed (s k (v k) (p k).steps) L t (X k) (X (k+1)) (B k) (B (k+1))) →
    let P := dyadicRange A.T D t
    let Q := dyadicRange A.T D u
    ∀ F ∈ B 0, δ ≤ totalPair P Q 1 F → X 0 ≤ X m ∧ ∃ W ∈ B m, v m ≤ totalPair P Q 1 W := by
  let R := {x : ℝ // 0 < x}
  choose g hg using fun k (x : R) => A.layer_limits e hL (s k x.val) x.property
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

