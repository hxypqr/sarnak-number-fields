module

public import SarnakK.RowBridgeInvariant
public import SarnakK.RowBridgeGridPacket

/-!
# Propagation of the geometric invariant with the arithmetic entropy packet
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

open Hecke PrimeTransfer EntropyGrid
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {G : RowGeometry e} {A : EntropyState e R U}
    {Z : BallSupply K} {C L : ℕ} {P : Source Z} {W : Mesh K C L}
local notation "dK" => Module.finrank ℚ K
open EntropyScale
variable {u M g r₀ : ℝ} {B : Chain P W u} {L₀ : ℕ} {j : ℕ}
local notation "θ" => theta dK u

variable (s : RowInvariant B G r₀ L₀ j A) (F : B.Fits M g G.C L₀)
    (hj : j < depth u) (h : A.Rate ((B.plan M g).cap j) ((B.plan M g).g j))

include s F hj

set_option maxHeartbeats 2200000 in
theorem RowInvariant.next
    (E : EntropyPacket A (B.layer j) ((B.plan M g).cap j) ((B.plan M g).g j)
      (θ^(3*dK)) (B.price j) (θ^(2+8*dK)))
    (b : (B.layer j).Tuple) (t : BalancedWindow G (E.geometry b).target)
    (he : t.scale = s.window.scale * (B.layer j).spanSize b)
    (hr : t.r = s.window.r / θ) (hl : t.L = shrinkSides s.window.L θ) :
    Nonempty (RowInvariant B G r₀ L₀ (j+1) ((E.layer h).child b)) ∧
      rowScale L₀ θ (j+1) ((E.layer h).child b) =
        rowScale L₀ θ j A * (B.layer j).spanSize b := by
  have hl' : t.L = rowSide L₀ θ (j+1) := by rw [hl,s.side,rowSide]
  refine ⟨⟨⟨t,?_,hl',?_,?_,?_⟩⟩,?_⟩
  · rw [hr,s.radius,div_div,pow_succ]
  · rw [he]
    have hz := ((B.layer j).spanSize_pos b).le
    exact ⟨(F.range_lo j hj b).trans (mul_le_mul_of_nonneg_right s.size.1 hz),
      (mul_le_mul_of_nonneg_right s.size.2 hz).trans (F.range_hi j hj b)⟩
  · rw [E.child_bill h b]
    have hx := s.window.x_one (B.level j) (s.separate F hj)
    have hh := (B.layer j).publicCost_bound b E.pairwise (slots_prime _) (fun a => hx a (b a))
      (s.period.trans (F.period j hj b))
    exact hh.trans ((le_add_of_nonneg_left (scale_pos K _).le).trans (F.charge j hj b))
  · intro k hk hk' l
    exact E.child_coprime h b (s.fresh k (Nat.le_of_succ_le hk) hk' l)
      (fun i => B.across hk i l)
  · rw [rowScale_of_side (A := (E.layer h).child b) t hl',s.scale,he]

set_option maxHeartbeats 4000000 in
theorem RowInvariant.step (hR : Tendsto R (U : Filter ℕ) atTop) :
    ∃ E : EntropyPacket A (B.layer j) ((B.plan M g).cap j) ((B.plan M g).g j)
      (θ^(3*dK)) (B.price j) (θ^(2+8*dK)),
      ∀ b, Nonempty (RowInvariant B G r₀ L₀ (j+1) ((E.layer h).child b)) ∧
        rowScale L₀ θ (j+1) ((E.layer h).child b) =
          rowScale L₀ θ j A * (B.layer j).spanSize b := by
  have hf : (1 + G.C/L)^Fintype.card (Fin (width u)) ≤ θ := by
    rw [Fintype.card_fin]
    exact theta_mesh dK B.one ((by norm_num : (0:ℝ) ≤ 2).trans G.large) F.mesh
  obtain ⟨E,hE⟩ := s.window.packet (B.level j) hR (s.fresh j le_rfl hj) (B.layer_pairwise j)
    (theta_gt dK B.one) (theta_le Module.finrank_pos B.one) hf
    (s.length F hj) (s.separate F hj) (F.thin j hj) (B.price_bound j) (F.price j hj)
    (zero_le_one.trans h.one) ((F.rate j hj).trans (s.counts F hj.le).1)
    (fun b => s.period.trans (F.period j hj b))
  refine ⟨E,fun b => ?_⟩
  obtain ⟨t,he,hr,hl⟩ := hE b
  exact s.next F hj h E b t he hr hl

end SarnakK.OrdinaryLaw
