module

public import SarnakK.RowSignPriceBound

/-!
# Separating the small complexity scale from the large spatial scale
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}


private structure LocalData (e : Coordinates K) (r d m : ℕ) where
  A : Stage e r
  D : ℝ
  Q : ℝ
  X : ℝ
  C : ℝ
  B : ℝ
  H : ℝ
  T₀ : ℝ
  degree : A.d = d
  scale : A.law.scale ≤ D^m
  base : 2 ≤ D
  lower : D ≤ Q
  upper : Q ≤ X
  band : 1 ≤ C ∧ C ≤ D^m
  near : 1 ≤ B ∧ B ≤ D^m
  horiz : 0 ≤ H ∧ H ≤ X^m
  price : 1 ≤ T₀ ∧ T₀ ≤ D^m

open PowerBound

set_option maxHeartbeats 2200000 in
theorem local_budget (e : Coordinates K) (r d m : ℕ) {F F' : ℝ} (hF : 0 < F) (hF' : 0 < F') :
    ∃ k j : ℕ, 1 ≤ k ∧ ∀ D Q X C B H T₀ : ℝ,
      2 ≤ D → D ≤ Q → Q ≤ X → 1 ≤ C → C ≤ D^m → 1 ≤ B → B ≤ D^m →
      0 ≤ H → H ≤ X^m → 1 ≤ T₀ → T₀ ≤ D^m → ∀ {A : Stage e r},
      A.d = d → A.law.scale ≤ D^m →
      let T := initialCost (d+d) C B F T₀
      ∃ L : Ladder A.law.scale T (d+d), Prices A C L (D^k) ∧
        errorCost J d (d+d) A.law.scale C Q T (X^m) H F' ≤ X^j := by
  let ι := LocalData e r d m
  let D (i : ι) := i.D
  let X (i : ι) := i.X
  let T (i : ι) := initialCost (d+d) i.C i.B F i.T₀
  have hD : ∀ i : ι, 2 ≤ D i := fun i => i.base
  have hdx : ∀ i, D i ≤ X i := fun i => i.lower.trans i.upper
  have hX : ∀ i, 2 ≤ X i := fun i => (hD i).trans (hdx i)
  have hb : PowerBound D (fun i => i.A.law.scale) :=
    of_le hD (fun i => i.A.law.pos) (fun i => i.scale)
  have hc : PowerBound D (fun i => i.C) :=
    of_le hD (fun i => zero_le_one.trans i.band.1) (fun i => i.band.2)
  have hg : PowerBound D (fun i => i.B) :=
    of_le hD (fun i => zero_le_one.trans i.near.1) (fun i => i.near.2)
  have ht₀ : PowerBound D (fun i => i.T₀) :=
    of_le hD (fun i => zero_le_one.trans i.price.1) (fun i => i.price.2)
  have ht : PowerBound D T := hc.initial hg (const hD hF.le) ht₀ _
  let L (i : ι) : Ladder i.A.law.scale (T i) (d+d) := ladder _ _ _
  obtain ⟨k,hk,hk'⟩ := prices (A := fun i => i.A) L (fun i => i.degree) hb hc ht
  have hq : PowerBound X (fun i => i.Q) := of_le (m := 1) hX
    (fun i => zero_le_two.trans (i.base.trans i.lower)) (fun i => by rw [pow_one]; exact i.upper)
  have hh : PowerBound X (fun i => i.H) := of_le hX (fun i => i.horiz.1) (fun i => i.horiz.2)
  have hx : PowerBound X X := of_le (m := 1) hX (fun i => zero_le_two.trans (hX i))
    (fun _ => by rw [pow_one])
  obtain ⟨j,hj⟩ := (err J d (d+d) (hb.raise hdx) (hc.raise hdx) hq (ht.raise hdx)
    (hx.pow m) hh (const hX hF'.le)).bound
  refine ⟨k,j,hk,?_⟩
  intro D Q X C B H T₀ hD hq hx hc hc' hb hb' hh hh' ht ht' A ha hs
  let i : ι := ⟨A,D,Q,X,C,B,H,T₀,ha,hs,hD,hq,hx,⟨hc,hc'⟩,⟨hb,hb'⟩,⟨hh,hh'⟩,⟨ht,ht'⟩⟩
  exact ⟨L i,hk' i,hj i⟩

end SarnakK.SimLift
