module

public import SarnakK.HeckeBridgeCalibrationSequence

/-!
# Choosing the calibrated parameters in the actual layer argument

The energy constants depend on the fixed annulus and the late
prime supply. The count fixes the narrow source before its cost
enters the next correlation threshold.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {L δ M T : ℝ} {A : BallSupply K}

set_option maxHeartbeats 1300000 in
theorem BallSupply.counted_step (A : BallSupply K) (e : Coordinates K) (hL : 1 < L) :
    ∃ M T : ℝ, 0 < M ∧ 0 ≤ T ∧ ∀ δ : ℝ, 0 < δ → ∀ s : ℕ → JumpSource A,
    ∃ p : JumpLimits, p.steps = jumpCount δ M T ∧
      p.bias = jumpBias δ M (s p.steps).c p.steps ∧ p.transfer A (s p.steps) L δ := by
  obtain ⟨M,T,hM,hT,hstep⟩ := A.layer_step_parameters e hL
  refine ⟨M,T,hM,hT,?_⟩
  intro δ hδ s
  let m := jumpCount δ M T
  let d := calibratedJump hδ hM T (s m).c (s m).bound
  obtain ⟨w,N,hw,Y,η,hY,hη,h⟩ := hstep δ hδ (s m).H (s m).sub (s m).c
    (s m).G (s m).cost (s m).bound d
  refine ⟨⟨w,N,m,Y,η,d.e,d.v,hw,hY,hη,d.epos,d.vpos⟩,rfl,rfl,?_⟩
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

structure MeshSequence.Counted (q : MeshSequence A e S L δ) (M T : ℝ) : Prop where
  energy : 0 < M
  initial : 0 ≤ T
  count : ∀ j, (q.p j).steps = jumpCount (q.v j) M T
  bias : ∀ j, (q.p j).bias = jumpBias (q.v j) M (q.s j).c (q.p j).steps

theorem mesh_counted (model : CutModel e S) (apx : ShortCutApproximation e S)
    (A : BallSupply K) (hm : MitsuiBalls K) (hL : 1 < L) :
    ∃ M T : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ q : MeshSequence A e S L δ, q.Counted M T := by
  obtain ⟨s,hs⟩ := mesh_iteration model apx A hm hL
  obtain ⟨M,T,hM,hT,hstep⟩ := A.counted_step e (show 1 < 4*L by linarith)
  refine ⟨M,T,?_⟩
  intro δ hδ
  let R := {x : ℝ // 0 < x}
  choose g hcount hbias hg using fun j (x : R) => hstep x.val x.property (s j)
  let v : ℕ → R := Nat.rec (motive := fun _ => R) ⟨δ,hδ⟩ fun j x =>
    ⟨min (x.val / 2) (g j x).bias,lt_min (half_pos x.property) (g j x).gain⟩
  let p (j : ℕ) := g j (v j)
  obtain ⟨N,hN⟩ := hs p
  exact ⟨⟨fun j => s j (p j).steps,fun j => (v j).val,p,N,rfl,fun j => (v j).property,
    fun _ => rfl,fun j => hg j (v j),hN⟩,hM,hT,fun j => hcount j (v j),fun j => hbias j (v j)⟩

theorem MeshSequence.Counted.bounded {q : MeshSequence A e S L δ} (b : q.Counted M T)
    {R a : ℕ} (hR : 64 ≤ R) (hM : M ≤ R) (hT : T ≤ R)
    (hc : ∀ j, (q.s j).c ≤ (2:ℝ)^((biasIndex R (q.v j))^a))
    (hN : TowerBound q.N) (hw : TowerBound (fun j => (q.p j).width)) : q.Bounded :=
  MeshSequence.Calibrated.bounded (M := M) (T := T) (R := R) (a := a)
    ⟨b.energy,b.initial,hR,hM,hT,b.count,b.bias,hc⟩ hN hw

end SarnakK.Hecke
