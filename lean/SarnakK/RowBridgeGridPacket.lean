module

public import SarnakK.RowBridgeGrid
public import SarnakK.RowBridgeAdvance
public import SarnakK.RowBridgePacket

/-!
# A packet and its successor windows for an entire family of prime cells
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
variable {S : Type} [Fintype S] (s : BalancedWindow G A.toEntropyWindow)
    (B : S → EntropyGrid.Range P W) {θ M g T : ℝ}

include s in
theorem BalancedWindow.x_one
    (hsep : ∀ a j, G.C * Fintype.card A.V < (slots B).x a j)
    (a : S) (j : (B a).Cell) : 1 ≤ (slots B).x a j := by
  have h : 1 ≤ (Fintype.card A.V : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (one_le_mul_of_one_le_of_one_le
    ((by norm_num : (1:ℝ) ≤ 2).trans G.large) h).trans (hsep a j).le

set_option maxHeartbeats 4500000 in
theorem BalancedWindow.packet
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (old : ∀ l, IsCoprime A.q ((slots B).ideals l))
    (hp : Pairwise (fun i j => IsCoprime ((slots B).ideals i) ((slots B).ideals j)))
    (hθ : 1 < θ) (hu : θ ≤ 2) (hf : (1 + G.C/L)^Fintype.card S ≤ θ)
    (hL : 8 * (G.C + 3) ≤ (s.L : ℝ) * (θ - 1))
    (hsep : ∀ a j, G.C * Fintype.card A.V < (slots B).x a j)
    (hs : ∑ a, ((slots B).v a)⁻¹ ≤ 1/12)
    (hpen : ∀ b, (slots B).penalty b ≤ T)
    (hprice : 8 * θ^(3*dK) * T ≤ Real.exp (g/10))
    (hM : 0 ≤ M) (hrate : residueFactor K * M * Real.exp (3*g/2) ≤ Fintype.card A.V)
    (hq : ∀ b, 1 + Real.log (2 * (Ideal.absNorm A.q : ℝ)) ≤ (slots B).spanSize b) :
    ∃ E : EntropyPacket A (slots B) M g (θ^(3*dK)) T (θ^(2+8*dK)),
      ∀ b, ∃ t : BalancedWindow G (E.geometry b).target,
        t.scale = s.scale * (slots B).spanSize b ∧
        t.r = s.r / θ ∧ t.L = shrinkSides s.L θ := by
  have hgeo (b : (slots B).Tuple) := s.extend hR (gridRows G B b hp hf)
    (chosenIdeals_coprime _ hp b) hθ hu hL
    (fun i => (hsep i.1 (b i.1)).trans_le ((slots B).norm_lower i.1 (b i.1) i.2))
  choose F t ht using hgeo
  let E := (slots B).packet old hp (slots_prime B) (s.x_one B hsep)
    hs (pow_nonneg (zero_le_one.trans hθ.le) _) F (one_le_pow₀ hθ.le)
    (fun b => (ht b).2.2.2) hpen hprice hM hrate hq
  exact ⟨E,fun b => ⟨t b,(ht b).1,(ht b).2.1,(ht b).2.2.1⟩⟩

end SarnakK.OrdinaryLaw
