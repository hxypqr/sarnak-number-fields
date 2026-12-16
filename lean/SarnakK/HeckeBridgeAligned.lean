module

public import SarnakK.HeckeBridgeLayers
public import SarnakK.HeckeBridgeDictionary

/-!
# An aligned length jump with explicit numerical scale conditions

The two lower grids use exactly the same annular index set. Their
sides differ by a power of two. A single polynomial exponent for
the two local word dictionaries suffices for simultaneous removal.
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

theorem gridRadius_square (K : Type) [Field K] [NumberField K] (b : ℕ) :
    ((2^b : ℕ) : ℝ)^2 ≤ gridRadius K b := by
  have h : (1:ℝ) ≤ ((2^b : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ (2:ℕ)^b from one_le_pow₀ (by decide))
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  refine (pow_le_pow_right₀ h (by omega : 2 ≤ Module.finrank ℚ K+1)).trans ?_
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem shifted_square {h ℓ n : ℕ} (hh : h ≤ 2^ℓ) (hn : 5*ℓ ≤ n) :
    (2^ℓ*h)^2 ≤ 2^(n-ℓ) := by
  calc
    _ ≤ ((2:ℕ)^ℓ*2^ℓ)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _
    _ = 2^((ℓ+ℓ)*2) := by rw [pow_mul,pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)

set_option maxHeartbeats 1500000 in
private theorem JumpLimits.aligned_data (p : JumpLimits) {A : BallSupply K} (s : JumpSource A)
    (e : Coordinates K) {L : ℝ} (hL : 1 < L) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ h ℓ n b t : ℕ,
    N ≤ ℓ → h ≤ 2^ℓ → 5*ℓ ≤ n → p.width*n ≤ b → (b+1)^4 ≤ h → b ≤ t →
    ∀ Y : ℝ, gridRadius K b ≤ Y →
    ∀ B B' : Set Test, GridBook e (2*L) Y h k δ B →
      GridBook e (2*L) Y (2^ℓ*h) k δ B' →
      let X := (h:ℝ)*Y
      let Z := ((2^ℓ*h : ℕ) : ℝ)*Y
      p.cutoff ≤ n ∧ 2*ℓ ≤ n ∧ X ≤ Z ∧ p.Y ≤ X / ((2^b : ℕ) : ℝ) ∧
        s.H.Dictionary (annulus K (2*L) X) (Finset.Ico (n-ℓ) b) B p.η ∧
        s.H.Dictionary (annulus K (2*L) Z) (Finset.Ico (n-ℓ) b) B' p.η := by
  obtain ⟨δ,hδ,N,hN⟩ := s.H.grid_dictionary e (show 1 < 2*L by linarith) p.disc k
  have ht : Tendsto (fun b : ℕ => ((2^b : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop p.Y))
  refine ⟨δ,hδ,N+M+p.cutoff,?_⟩
  intro h ℓ n b t hℓ hh hn hw hb hbt Y hY B B' hB hB'
  have hnb := (Nat.le_mul_of_pos_left n p.wide.le).trans hw
  have hbh : b+1 ≤ h := by
    refine le_trans ?_ hb
    simpa only [pow_one] using
      pow_le_pow_right₀ (by omega : 1 ≤ b+1) (by decide : 1 ≤ 4)
  have hpow : h ≤ 2^ℓ*h := Nat.le_mul_of_pos_left _ (by positivity)
  have hpow' := shifted_square hh hn
  have hyy := (gridRadius_square K b).trans hY
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hyy
  refine ⟨by omega,by omega,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hpow) hy.le,?_,hN h (n-ℓ) b (by omega) (by omega) (by omega) hb
      ((Nat.pow_le_pow_left hpow 2).trans hpow') Y hY B hB,
    hN (2^ℓ*h) (n-ℓ) b (by omega) (by omega) (by omega) (hb.trans hpow) hpow'
      Y hY B' hB'⟩
  rw [le_div_iff₀ (by positivity : 0 < ((2^b : ℕ) : ℝ))]
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  exact (mul_le_mul_of_nonneg_right (hM b (by omega)) (by positivity)).trans
    ((sq ((2^b : ℕ) : ℝ)).symm.trans_le (hyy.trans (le_mul_of_one_le_left hy.le hh')))

set_option maxHeartbeats 1500000 in
theorem JumpLimits.aligned (p : JumpLimits) {A : BallSupply K} (s : JumpSource A)
    (e : Coordinates K) {L : ℝ} (hL : 1 < L) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ h ℓ n b t : ℕ,
    N ≤ ℓ → h ≤ 2^ℓ → 5*ℓ ≤ n → p.width*n ≤ b → (b+1)^4 ≤ h → b ≤ t →
    ∀ Y : ℝ, gridRadius K b ≤ Y →
    ∀ B B' : Set Test, GridBook e (2*L) Y h k δ B →
      GridBook e (2*L) Y (2^ℓ*h) k δ B' →
      (∀ W ∈ B', -W ∈ B') →
      (∀ i ∈ Finset.Ico n b, s.H.LiftPass B B' i ℓ p.steps s.c s.G p.error) →
      p.Allowed s L t (h*Y) (((2^ℓ*h : ℕ) : ℝ)*Y) B B' := by
  obtain ⟨δ,hδ,N,hN⟩ := p.aligned_data s e hL k
  refine ⟨δ,hδ,N,?_⟩
  intro h ℓ n b t hℓ hh hn hw hb hbt Y hY B B' hB hB' hneg hlift
  obtain ⟨hcut,h₂,hz,hx,hd,hd'⟩ := hN h ℓ n b t hℓ hh hn hw hb hbt Y hY B B' hB hB'
  exact ⟨n,b,ℓ,hcut,hw,h₂,hbt,hz,hx,hd,hd',hneg,hlift⟩

set_option maxHeartbeats 1500000 in
theorem JumpLimits.layer_aligned (p : JumpLimits) {A : BallSupply K} (s : JumpSource A)
    (e : Coordinates K) {L : ℝ} (hL : 1 < L) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ h ℓ n b t : ℕ,
    N ≤ ℓ → h ≤ 2^ℓ → 5*ℓ ≤ n → p.width*n ≤ b → (b+1)^4 ≤ h → b ≤ t →
    ∀ Y : ℝ, gridRadius K b ≤ Y →
    ∀ B W B' : Set Test, GridBook e (2*L) Y h k δ W →
      GridBook e (2*L) Y (2^ℓ*h) k δ B' →
      (∀ W ∈ B', -W ∈ B') →
      (∀ i ∈ Finset.Ico n b, s.H.LayerPass B W B' i ℓ p.steps s.c s.G p.error) →
      p.LayerAllowed s L t (h*Y) (((2^ℓ*h : ℕ) : ℝ)*Y) B B' := by
  obtain ⟨δ,hδ,N,hN⟩ := p.aligned_data s e hL k
  refine ⟨δ,hδ,N,?_⟩
  intro h ℓ n b t hℓ hh hn hw hb hbt Y hY B W B' hB hB' hneg hlift
  obtain ⟨hcut,h₂,hz,hx,hd,hd'⟩ := hN h ℓ n b t hℓ hh hn hw hb hbt Y hY W B' hB hB'
  exact ⟨n,b,ℓ,W,hcut,hw,h₂,hbt,hz,hx,hd,hd',hneg,hlift⟩

theorem width_fits {w ℓ h : ℕ} (hw : (5*w+1)^4 ≤ ℓ) (hh : ℓ^5 ≤ h) :
    (w*(5*ℓ)+1)^4 ≤ h := by
  have hℓ : 1 ≤ ℓ := (one_le_pow₀ (by omega : 1 ≤ 5*w+1)).trans hw
  calc
    _ ≤ ((5*w+1)*ℓ)^4 := Nat.pow_le_pow_left (by nlinarith) _
    _ = (5*w+1)^4 * ℓ^4 := mul_pow _ _ _
    _ ≤ ℓ * ℓ^4 := Nat.mul_le_mul_right _ hw
    _ = ℓ^5 := (pow_succ' _ _).symm
    _ ≤ _ := hh

theorem JumpLimits.fixed (p : JumpLimits) {A : BallSupply K} (s : JumpSource A)
    (e : Coordinates K) {L : ℝ} (hL : 1 < L) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ h ℓ t : ℕ,
    N ≤ ℓ → ℓ^5 ≤ h → h ≤ 2^ℓ → p.width*(5*ℓ) ≤ t →
    ∀ Y : ℝ, gridRadius K (p.width*(5*ℓ)) ≤ Y →
    ∀ B B' : Set Test, GridBook e (2*L) Y h k δ B →
      GridBook e (2*L) Y (2^ℓ*h) k δ B' →
      (∀ W ∈ B', -W ∈ B') →
      (∀ i ∈ Finset.Ico (5*ℓ) (p.width*(5*ℓ)), s.H.LiftPass B B' i ℓ p.steps s.c s.G p.error) →
      p.Allowed s L t (h*Y) (((2^ℓ*h : ℕ) : ℝ)*Y) B B' := by
  obtain ⟨δ,hδ,N,hN⟩ := p.aligned s e hL k
  refine ⟨δ,hδ,max N ((5*p.width+1)^4),?_⟩
  intro h ℓ t hℓ hh hh' ht
  exact hN h ℓ (5*ℓ) (p.width*(5*ℓ)) t ((le_max_left _ _).trans hℓ) hh' le_rfl le_rfl
    (width_fits ((le_max_right _ _).trans hℓ) hh) ht

theorem JumpLimits.layer_fixed (p : JumpLimits) {A : BallSupply K} (s : JumpSource A)
    (e : Coordinates K) {L : ℝ} (hL : 1 < L) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ h ℓ t : ℕ,
    N ≤ ℓ → ℓ^5 ≤ h → h ≤ 2^ℓ → p.width*(5*ℓ) ≤ t →
    ∀ Y : ℝ, gridRadius K (p.width*(5*ℓ)) ≤ Y →
    ∀ B W B' : Set Test, GridBook e (2*L) Y h k δ W →
      GridBook e (2*L) Y (2^ℓ*h) k δ B' →
      (∀ W ∈ B', -W ∈ B') →
      (∀ i ∈ Finset.Ico (5*ℓ) (p.width*(5*ℓ)), s.H.LayerPass B W B' i ℓ p.steps s.c s.G p.error) →
      p.LayerAllowed s L t (h*Y) (((2^ℓ*h : ℕ) : ℝ)*Y) B B' := by
  obtain ⟨δ,hδ,N,hN⟩ := p.layer_aligned s e hL k
  refine ⟨δ,hδ,max N ((5*p.width+1)^4),?_⟩
  intro h ℓ t hℓ hh hh' ht
  exact hN h ℓ (5*ℓ) (p.width*(5*ℓ)) t ((le_max_left _ _).trans hℓ) hh' le_rfl le_rfl
    (width_fits ((le_max_right _ _).trans hℓ) hh) ht

end SarnakK.Hecke


