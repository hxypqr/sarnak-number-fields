module

public import SarnakK.HeckeBridgeJumpScale
public import SarnakK.HeckeBridgeBudgetRate
public import SarnakK.HeckeBridgeSupplyCells

/-!
# Tower bounds for every numerical field of a jump
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

variable {A : BallSupply K} {L δ M T c : ℝ} {v : ℕ → ℝ} {n : ℕ → ℕ}

structure ControlledLimits (p : ℕ → JumpLimits) : Prop where
  width : TowerBound (fun j => (p j).width)
  start : TowerBound (fun j => (p j).cutoff)
  depth : TowerBound (fun j => (p j).steps)
  size : RealTowerBound (fun j => (p j).Y)
  accuracy : RealTowerBound (fun j => (p j).η⁻¹)
  precision : RealTowerBound (fun j => (p j).error⁻¹)

theorem BallSupply.LayerTransfer.jump {s : JumpSource A}
    {d : JumpParameters δ M T s.c s.G} {w N : ℕ} {Y η : ℝ}
    (h : A.LayerTransfer s.H L δ d Y η w N)
    (hw : 1 < w) (hY : 0 < Y) (hη : 0 < η) :
    JumpLimits.transfer ⟨w,N,d.m,Y,η,d.e,d.v,hw,hY,hη,d.epos,d.vpos⟩ A s L δ := by
  intro D t u hLate X Z hceil B B' hmodel P Q F hF hδ'
  obtain ⟨n,b,ℓ,W,hn,hb,hℓ,ht,hZ,hX,hB,hB',hneg,hl⟩ := hmodel
  have hbu := ht.trans ((Nat.le_mul_of_pos_left t hLate.wide.le).trans hLate.separated)
  have hx : 0 < X := by
    have hp : 0 < X / ((2^b : ℕ) : ℝ) := hY.trans_le hX
    simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < ((2^b : ℕ) : ℝ))).mp hp
  have hm := hceil.trans (div_le_div_of_nonneg_left hx.le
    (by positivity : 0 < ((2^b : ℕ) : ℝ))
    (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hbu)))
  exact ⟨hZ,h D n b ℓ t u hLate hn hb hℓ ht X Z hZ hX hm B W B' hB hB' hneg hl F hF hδ'⟩

set_option maxHeartbeats 1400000 in
theorem BallSupply.step_rates (A : BallSupply K) (e : Coordinates K) (hL : 1 < L) :
    ∃ M T : ℝ, 0 < M ∧ 0 ≤ T ∧
    ∀ {δ c v n}, JumpScale δ M T c v n →
    ∀ s : ℕ → JumpSource A, (∀ j, (s j).c = c) →
      BallSupply.ControlledSupply (fun j => (s j).H) →
      RealTowerBound (fun j => (s j).G) →
    ∃ p : ℕ → JumpLimits, ControlledLimits p ∧
      (∀ j, (p j).steps = n j) ∧
      (∀ j, (p j).bias = jumpBias (v j) M c (n j)) ∧
      ∀ j, (p j).transfer A (s j) L (v j) := by
  obtain ⟨M,T,Y₁,hM,hT,hstep⟩ := A.layer_constants e hL
  obtain ⟨C,F,Y₂,hC,hF,hb⟩ := A.removal_constants e (show 1 < 2*L by linarith)
  refine ⟨M,T,hM,hT,?_⟩
  intro δ c v n x s hc hs hg
  let d (j : ℕ) := calibratedJump (x.pos j) hM T (s j).c (s j).bound
  have hm (j) : (d j).m = n j := (x.count j).symm
  have hv (j) : (d j).v = jumpBias (v j) M c (n j) := by
    rw [x.count,← hc j]
    rfl
  have he (j) : (d j).e = jumpError (v j) M (s j).G (n j) := by
    rw [x.count]
    rfl
  have hvt : RealTowerBound (fun j => (d j).v⁻¹) := by simpa only [hv] using x.bias
  have het : RealTowerBound (fun j => (d j).e⁻¹) := by
    simpa only [he] using x.error hM hg (fun j => (s j).bound)
  obtain ⟨η,D,N,b⟩ := hs.band_rate (fun j => (s j).sub) hC hF (fun j => (d j).vpos) hvt
  obtain ⟨N',hN',hfull⟩ := hs.full_rate (fun j => (s j).sub)
    (fun j => (d j).epos) het (fun j => (s j).bound) hg
  let Y := max 1 (max Y₁ Y₂)
  have hY : 0 < Y := zero_lt_one.trans_le (le_max_left _ _)
  have hη (j) : 0 < η j / 3 := div_pos (b.pos j) (by norm_num)
  let p (j : ℕ) : JumpLimits :=
    ⟨D j,max (N j) (2*N' j),(d j).m,Y,η j / 3,(d j).e,(d j).v,b.wide j,hY,hη j,
      (d j).epos,(d j).vpos⟩
  refine ⟨p,⟨b.width,b.start.maximum ((TowerBound.const 2).mul hN'),?_,.const Y,
    b.accuracy.inv_quotient (.const 3) (fun _ => by norm_num),het⟩,hm,hv,?_⟩
  · exact x.depth.mono fun j => (hm j).le
  intro j
  have hu := hb (s j).H (s j).sub (d j).vpos (b.pos j) (b.budget j)
  have ht := hstep (v j) (x.pos j) (s j).H (s j).c (s j).G (s j).cost (s j).bound
    (d j) hu.three (hfull j)
  exact BallSupply.LayerTransfer.jump (s := s j) ht (b.wide j) hY (hη j)

end SarnakK.Hecke
