module

public import SarnakK.RaisingBridgeTileRate
public import SarnakK.RaisingBridgeGraphTower

/-!
# Deleting the entire ordered mark with controlled thresholds

Only the primary prime powers enter the CRT period. All secondary
labels may be as large as the marked window allows.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Ordered

variable {P : Finset (𝓞 K)} {A : BallSupply K} {a b B J i u H : ℕ} {X : ℝ}

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {L : ℝ}

theorem primary_threshold {p : ℕ → ℕ → Prop} {q : ℝ → Prop}
    (ha : 0 < a) (hp : TowerEventually p) (hq : ∀ᶠ X in atTop, q X) :
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ m : ℕ, ∀ X : ℝ, (T m : ℝ) ≤ X →
      ∀ {b B J i u H : ℕ}, MarkedWindow a b B J i u H X → p m i ∧ q X := by
  obtain ⟨N,hN,hn⟩ := hp
  obtain ⟨t,ht⟩ := eventually_atTop.mp hq
  obtain ⟨r,hr⟩ := exists_nat_gt t
  have h := (((TowerBound.const a).mul hN).add (TowerBound.const 1)).exp.exp
  refine ⟨_,h.maximum (TowerBound.const r),?_⟩
  intro m X hx b B J i u H hw
  exact ⟨hn m i (hw.primary_index ha ((Nat.cast_le.mpr (le_max_left _ _)).trans hx)),
    ht X (hr.le.trans ((Nat.cast_le.mpr (le_max_right _ _)).trans hx))⟩

theorem primary_grid (e : Coordinates K) (hL : 1 < L) (B J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, 1 < Real.log X ∧
      ∀ {a b i u H : ℕ}, MarkedWindow a b B J i u H X →
        (∀ z ∈ annulus K L X, ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X) ∧
        AnnulusGrid e (4*L) (X/((2^u : ℕ):ℝ)/((2^i : ℕ):ℝ)) (2^i) C 1 := by
  obtain ⟨C,hC,h⟩ := annulus_grid e (show 1 < 4*L by linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h 1 zero_lt_one)
  obtain ⟨_,_,hroom⟩ := mark_room e hL B J
  refine ⟨C,hC,?_⟩
  filter_upwards [hroom,log_room T (B+1)] with X hx hr
  refine ⟨hx.2.1,?_⟩
  intro a b i u H hw
  refine ⟨(hx.2.2 hw).1,hT _ ?_ _ (by positivity)⟩
  rw [div_div]
  exact hr _ (by positivity) (hw.tile_volume hx.2.1)

set_option maxHeartbeats 1400000 in
theorem CutModel.tower_deletion (model : CutModel e S) (A : BallSupply K) :
    TowerDeletion A e S := by
  intro a b B J ha hb _ hJ L hL β c g k hk θ hθ ht
  obtain ⟨C,hC,hgrid⟩ := primary_grid e hL B J
  have hη (m) : 0 < θ m/(2*C)^dK := div_pos (hθ m) (by positivity)
  have he := model.primary_envelope A a (by omega : 0 < J) hk hη (inv_divide_rate hθ ht)
  have hp := he.and (TowerEventually.of_fixed ((primary_square A J).and A.dyadic_away))
  obtain ⟨T,hT,hr⟩ := primary_threshold ha hp (hgrid.and (primary_room (K := K) B J))
  refine ⟨T,hT,?_⟩
  intro m X hX i u H hw hg P hP hm
  obtain ⟨⟨henv,hsq,hd⟩,⟨hx,hi⟩,hroom⟩ := hr m X hX hw
  obtain ⟨hgeom,G⟩ := hi hw
  let _ := gridClasses (primary_prime hP) J
  have hq : 0 < (2:ℕ)^u := by positivity
  have hH : 0 < H := hq.trans_le hw.long
  exact g.mark_deletion model.affine (zero_lt_one.trans hL) hq hH (hw.tile_side hb hx) hgeom
    G (mul_div_cancel₀ _ (by positivity)) (primary_prime hP) (primary_coprime hP)
    (fun p => hd i p.val (hP p.property)) (hroom hw hg _ (hsq P hP))
    (henv hx hw P hP hm)

theorem CutModel.tower_top_of_no_dense (model : CutModel e S) (ha : ThinBall A)
    (h : TowerNoDense A e S) : TowerTopCells A e S :=
  model.tower_top_of_graph ha (model.tower_deletion A) h

end SarnakK.PrimeTransfer
