module

public import SarnakK.SignBridgeMixed
public import SarnakK.SignBridgeNet

/-!
# Off-diagonal cancellation for two auxiliary bands

Only the first band needs many labels. The second is frozen in the
public residue, regardless of its size. A single packing bound for
intersections of two rows keeps the constants uniform in this choice.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open PrimeTransfer Filter Topology
open scoped Classical BigOperators

variable {R : Type} [CommRing R] {I Y D V J : Type} [Fintype V] [Fintype Y]
    [Fintype I] [Nonempty I] [Nonempty V] [Fintype J] [Nonempty J]
    (p : D → Ideal R) [∀ d, Fintype (R ⧸ p d)] (v : V → R)

def bandSite (d : Y → D) (w : Y → ℝ) (n : R) : V → ℝ :=
  publicBand (fun i x => Ideal.Quotient.mk (p i) (v x))
    d w (fun j => Ideal.Quotient.mk (p (d j)) n)

theorem remove_cross {A : ℝ → Finset R} {W : ℝ → ℝ} (reg : RegularWindows A W)
    (q : Ideal R) [Fintype (R ⧸ q)] (t : I → D) (d : Y → D)
    (hq : ∀ i, IsCoprime q (p (t i))) (hr : ∀ j, q ≤ p (d j))
    (hp : Pairwise (fun i j => IsCoprime (p (t i)) (p (t j))))
    (ht : ∀ i j, t i ≠ d j)
    (u : I → ℝ) (w : Y → ℝ) {κ B C : ℝ} (hκ : 0 < κ)
    (hu : ∀ i, |(Fintype.card I : ℝ) * u i| ≤ κ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hc : BlockCounts (fun i x => Ideal.Quotient.mk (p i) (v x)) B C)
    (ρ : R ⧸ q → ℝ) (hρ : ∀ b, 0 ≤ ρ b) (hmean : (𝔼 b, ρ b) = 1)
    (L : R ⧸ q → J → V → ℂ) (hL : ∀ b j x, ‖L b j x‖ ≤ 1)
    {η ε δ : ℝ} (hη : 0 ≤ η) (he : 0 < ε) (he' : ε ≤ 1) (hδ : 0 < δ)
    (hsize : (Fintype.card J : ℝ) ≤ Real.exp (ε^2/8 * Fintype.card I))
    (hlarge : 2 ≤ ε * (ε^2/8 * Fintype.card I)) :
    ∀ᶠ X in atTop, ∀ F : R → V → ℂ,
      (∀ n ∈ A X, 0 < ρ (Ideal.Quotient.mk q n) →
        ∃ j, ∀ x, ‖F n x - L (Ideal.Quotient.mk q n) j x‖ ≤ η) →
      (∑ n ∈ A X, ρ (Ideal.Quotient.mk q n) *
        ‖𝔼 x, ((bandSite p v t u n x * bandSite p v d w n x : ℝ) : ℂ) * F n x‖) ≤
      (A X).card * (κ*(B+2*C+1)*(4*ε+η)) + δ * W X := by
  let a := fun i x => Ideal.Quotient.mk (p i) (v x)
  let z := fun b j => Ideal.Quotient.factor (hr j) b
  let r := fun b i => frozenRow a d w (z b) (t i) (Fintype.card I * u i)
  have hB := hc.hA
  have hC := hc.hC
  have h := net_arithmetic reg q (fun i => p (t i)) hq hp ρ hρ hmean r
    (fun b j _ => L b j)
    (fun b i => frozenRow_sub a (z b) (t i) _)
    (fun b i => frozenRow_centered a (z b) (t i) _)
    (fun b _ hl i => frozenRow_bound a hc (ht i) hw hs (z b) (hu i) hl)
    (fun b j _ => hL b j) (by positivity) zero_lt_one hη he he' hδ hsize hlarge
  filter_upwards [h] with X hX F hF
  have hnet (n : R) (hn : n ∈ A X) (hpos : 0 < ρ (Ideal.Quotient.mk q n)) :
      ∃ j, ∀ (_ : I) (x : V), ‖F n x - L (Ideal.Quotient.mk q n) j x‖ ≤ η := by
    obtain ⟨j,hj⟩ := hF n hn hpos
    exact ⟨j,fun _ => hj⟩
  have hb := hX (fun n _ => F n) hnet
  refine le_trans ?_ (hb.trans_eq (by ring))
  refine Finset.sum_le_sum fun n _ => le_of_eq (congrArg
    (fun x : ℂ => ρ (Ideal.Quotient.mk q n) * ‖x‖) ?_)
  exact (frozenRow_average a t u (fun i => Ideal.Quotient.mk (p (t i)) n)
    (z (Ideal.Quotient.mk q n)) (F n) (w := w)).symm

end SarnakK.OrdinaryLaw
