module

public import SarnakK.HeckeBridgeBookRate
public import SarnakK.HeckeBridgeStepRate

/-!
# Fitting all supported lower dictionaries on a controlled jump schedule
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

variable {A : BallSupply K} {s : ℕ → JumpSource A} {e : Coordinates K}
    {L : ℝ} {S : Set (𝓞 K → ℂ)} {p : ℕ → JumpLimits}

def LayerRate (s : ℕ → JumpSource A) (e : Coordinates K) (S : Set Test)
    (L : ℝ) (n : ℕ → ℕ) : Prop :=
  ∀ {k : ℕ → ℕ}, TowerBound k → ∀ {ε : ℕ → ℝ}, (∀ m, 0 < ε m) →
    RealTowerBound (fun m => (ε m)⁻¹) →
    TowerEventually (fun m i => ∀ {h ℓ : ℕ} {Y : ℝ}, ShortScale K i h Y → ℓ ≤ i →
      (s m).H.LayerPass (cutMesh e S (k m) (meshWidth L m) Y h)
        (cutMesh e S (returnCuts K (k m) (n m)) (meshWidth L (m+1)) Y h)
        (cutMesh e S (returnCuts K (k m) (n m)) (meshWidth L (m+1)) Y (2^ℓ*h))
        i ℓ (n m) (s m).c (s m).G (ε m))

theorem ControlledLimits.cuts (hp : ControlledLimits p) (K : Type) [Field K] [NumberField K] :
    TowerBound (meshCuts K p) := by
  refine ((TowerBound.const (2*Module.finrank ℚ K)).add
    (hp.depth.sum.mul (TowerBound.const (4*Module.finrank ℚ K)))).mono fun k => ?_
  exact (meshCuts_eq _ _ _).le

theorem budget_floor {v Y : ℝ} {h b : ℕ} (hv : ⌈v⌉₊ ≤ b)
    (hh : 1 ≤ h) (hY : ((2^b : ℕ) : ℝ)^2 ≤ Y) : v ≤ (h:ℝ)*Y / ((2^b : ℕ) : ℝ) := by
  have hv' := (Nat.le_ceil v).trans (Nat.cast_le.mpr (hv.trans Nat.lt_two_pow_self.le))
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  rw [le_div_iff₀ (by positivity : 0 < ((2^b : ℕ) : ℝ))]
  exact (mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ ((2^b : ℕ) : ℝ))).trans
    ((sq _).symm.trans_le (hY.trans (le_mul_of_one_le_left ((sq_nonneg _).trans hY) hh')))

set_option maxHeartbeats 2800000 in
theorem ControlledLimits.fit (hp : ControlledLimits p)
    (hs : BallSupply.ControlledSupply (fun j => (s j).H))
    (model : CutModel e S) (hL : 1 < L)
    (steps : LayerRate s e S L (fun j => (p j).steps)) :
    ∃ N : ℕ → ℕ, TowerBound N ∧ ∀ {D m t H X h ℓ Y},
    JumpSchedule K p N D m t H X h ℓ Y →
    ∀ j < m, (p j).LayerAllowed (s j) (4*L) t
      ((h j:ℝ)*Y) ((h (j+1):ℝ)*Y)
      (meshStage e S p L Y h j) (meshStage e S p L Y h (j+1)) := by
  obtain ⟨M,hM,hm⟩ := hs.mesh_rate (fun j => (s j).sub) model hL
    (fun j => (p j).disc) hp.accuracy ((hp.cuts K).shift 1)
  obtain ⟨I,hI,hi⟩ := steps (hp.cuts K) (fun j => (p j).small) hp.precision
  let w (j : ℕ) := 5*(p j).width+1
  have hw : TowerBound w := ((TowerBound.const 5).mul hp.width).add (.const 1)
  refine ⟨fun j => M j+I j+(p j).cutoff+⌈(p j).Y⌉₊+w j^7+1,
    ((((hM.add hI).add hp.start).add hp.size.ceil).add (hw.pow 7)).add (.const 1),?_⟩
  intro D m t H X h ℓ Y schedule j hj
  obtain ⟨hn,hlo,hup,hside,ht,hy⟩ := schedule.early j hj
  let b := (p j).width*(5*ℓ j)
  have h₁ : 1 ≤ ℓ j := by omega
  have hl : ℓ j ≤ h j := (le_self_pow₀ h₁ (by decide : 8 ≠ 0)).trans hlo
  have h₅ : ℓ j^5 ≤ h j := (pow_le_pow_right₀ h₁ (by decide : 5 ≤ 8)).trans hlo
  have hb : 5*ℓ j ≤ b := Nat.le_mul_of_pos_left _ (p j).wide.le
  have h₇ : (5*(p j).width)^7 ≤ ℓ j :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (show w j^7 ≤ ℓ j by omega)
  have h₄ : (b+1)^4 ≤ h j :=
    width_fits ((pow_le_pow_right₀ (show 1 ≤ w j by unfold w; omega)
      (by decide : 4 ≤ 7)).trans (by omega)) h₅
  have hpow : h j ≤ 2^ℓ j*h j := Nat.le_mul_of_pos_left _ (by positivity)
  have hsquare := shifted_square hside (le_refl (5*ℓ j))
  obtain ⟨hw₁,_,hw₂⟩ := meshWidth_bounds hL (j+1)
  have hbook := hm j (h j) (5*ℓ j-ℓ j) b (by omega) (by omega) (by omega) h₄
    ((Nat.pow_le_pow_left hpow 2).trans hsquare) Y hy _ (zero_lt_one.trans hw₁) hw₂.le
  have hbook' := hm j (2^ℓ j*h j) (5*ℓ j-ℓ j) b (by omega) (by omega) (by omega)
    (h₄.trans hpow) hsquare Y hy _ (zero_lt_one.trans hw₁) hw₂.le
  unfold meshStage
  rw [schedule.next]
  refine ⟨5*ℓ j,b,ℓ j,_,by omega,le_rfl,by omega,ht,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpow) schedule.positive.le,
    budget_floor (by omega) (by omega) ((gridRadius_square K b).trans hy),
    hbook,hbook',meshWords_neg,?_⟩
  intro i hii
  obtain ⟨hscale,hli⟩ := short_at_width h₇ (schedule.dyadic j) hlo hup hside hy hii
  have hli' := (Finset.mem_Ico.mp hii).1
  exact hi j i (by omega) hscale hli

end SarnakK.Hecke
