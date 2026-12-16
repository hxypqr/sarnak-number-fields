module

public import SarnakK.RowBridgeResidues
public import SarnakK.LawEntropyRanges
public import SarnakK.SignBridgeLevel

/-!
# Period transport and cross-level disjointness for the prime chain
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

open Hecke PrimeTransfer EntropyGrid EntropyScale
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : EntropyState e R U}
    {X : EntropySlots K} {M g D T η : ℝ}
    (B : EntropyPacket A X M g D T η) (h : A.Rate M g) (b : X.Tuple)

theorem EntropyPacket.child_period :
    ((B.layer h).child b).q = A.q * ∏ l, chosenIdeals X.ideals b l :=
  IdealLaw.level_eq_product A.q (chosenIdeals X.ideals b)
    (fun i => B.old (chooseLabel b i)) (chosenIdeals_coprime X.ideals B.pairwise b)

theorem EntropyPacket.child_coprime {r : Ideal (𝓞 K)} (hr : IsCoprime A.q r)
    (hx : ∀ i, IsCoprime (X.ideals i) r) :
    IsCoprime ((B.layer h).child b).q r :=
  exposedLevel_coprime A.q (chosenIdeals X.ideals b) hr (fun i => hx (chooseLabel b i))

theorem EntropyPacket.child_bill :
    Real.log (2 * (Ideal.absNorm ((B.layer h).child b).q : ℝ)) = X.publicCost A.q b := by
  have hx (i) : (Ideal.absNorm (chosenIdeals X.ideals b i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (X.ne (chooseLabel b i)))
  have hq := Ideal.absNorm_eq_zero_iff.not.mpr A.ne
  rw [B.child_period h b,map_mul,map_prod,Nat.cast_mul,Nat.cast_prod,← mul_assoc,
    Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun i _ => hx i),
    Real.log_prod (fun i _ => hx i)]
  rfl

variable {Z : BallSupply K} {C L : ℕ} {P : Source Z} {W : Mesh K C L}
    {u : ℝ} (H : Chain P W u)

set_option maxHeartbeats 1600000 in
theorem EntropyGrid.Chain.across {i j : ℕ} (hij : i < j)
    (l : Labels (H.layer i).J (H.layer i).I) (m : Labels (H.layer j).J (H.layer j).I) :
    IsCoprime ((H.layer i).ideals l) ((H.layer j).ideals m) := by
  apply prime_ideal_coprime (slots_prime _ _) ((H.layer i).ne _) (slots_prime _ _)
    ((H.layer j).ne _)
  rintro he
  obtain ⟨hi,_⟩ := dyadic_ideal_unique Z.T Z.inj Z.bounds _ _ _
    ((H.level i l.1).member l.2.1 l.2.2) _ ((H.level j m.1).member m.2.1 m.2.2) he
  have hl : i * width u + l.1.val < j * width u + m.1.val := by
    refine lt_of_lt_of_le ?_ ((Nat.mul_le_mul_right (width u) (show i+1 ≤ j from hij)).trans
      (Nat.le_add_right _ _))
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left l.1.isLt _
  have hd : Disjoint (H.level i l.1).bands (H.level j m.1).bands := H.disjoint hl.ne
  exact Finset.disjoint_left.mp hd l.2.1.1.property (hi.symm ▸ m.2.1.1.property)

end SarnakK.OrdinaryLaw
