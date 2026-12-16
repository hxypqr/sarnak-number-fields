module

public import SarnakK.RowSignNetwork
public import SarnakK.TerminalColumns

/-!
# From terminal lattice relations to one small denominator in all degrees
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Overlap ColourMatrix OrbitOrders Matrix
open scoped Classical BigOperators ComplexConjugate

open Closure
variable {K : Type} [Field K] [NumberField K]
    {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ}
local notation "dK" => Module.finrank ℚ K

/-- A commuting homogeneous substitution, integral in the given
coefficient basis and split over a number field. -/
structure Substitution (A : 𝓞 K → Matrix ι ι ℤ) (d : ℕ) : Prop where
  colour : ColourMatrix A d
  positive : 0 < d
  polynomial : PolynomialEntries A
  split : ∃ L : Type, ∃ _ : Field L, ∃ _ : NumberField L,
    ∃ _ : Algebra K L, ∃ _ : FiniteDimensional K L, ∃ _ : IsScalarTower ℚ K L,
    ∃ κ : Type, ∃ u : (ι → L) → κ → L, Function.Injective u ∧
    ∃ σ : κ → Fin d → L ≃ₐ[ℚ] L, ∀ a x i, u ((A a).map (Int.castRingHom L) *ᵥ x) i =
      monomialValue (σ i) a * u x i

/-- Numerical parameters common to all degrees at the terminal level. -/
structure Route (P S : Finset (𝓞 K)) (t D : ℝ) (ℓ : ℕ) : Prop where
  positive : 0 < ℓ
  one : 1 ≤ D
  count : ∃ b : ℝ, 0 ≤ b ∧ b + 2 * (ℓ:ℝ) * dK * P.card ≤ t * (P.card:ℝ)^2 / 2 ∧
    (S.card:ℝ) * ((((ℓ*dK)^2)^ℓ:ℕ):ℝ) < b^ℓ
  removal : 2 * (dK:ℝ) * (Real.log D / Real.log 2) * P.card ≤ t * (P.card:ℝ)^2 / 4

/-- The terminal matrix estimates allow each degree to have its
own dimensions, operator bounds and error scale. -/
def FinalBounds (A : 𝓞 K → Matrix ι ι ℤ) (P : Finset (𝓞 K)) (M : 𝓞 K)
    (ℓ : ℕ) (D W : ℝ) (err : 𝓞 K → 𝓞 K × 𝓞 K → ι → ℝ)
    (G : Arcs I P) (S : Finset (𝓞 K)) : Prop :=
  ∃ Y C B H : ℝ, 1 ≤ Y ∧ 0 ≤ C ∧ 0 ≤ B ∧
    (∀ R T : List (𝓞 K), R.length = ℓ + ℓ → T.length = ℓ + ℓ →
      (∀ p ∈ R, p ∈ P) → (∀ p ∈ T, p ∈ P) → ∀ i j, |((A R.prod - A T.prod) i j : ℝ)| ≤ Y) ∧
    (∀ p ∈ P, ∀ x, ‖applyReal (A p) x‖ ≤ B * ‖x‖) ∧
    (∀ x, ‖x‖ ≤ C * ‖applyReal (A M) x‖) ∧
    (∀ l : List (𝓞 K), l.length < ℓ + ℓ → (∀ p ∈ l, p ∈ P) →
      ∀ y, ∀ e ∈ primeRow G S y, ‖applyReal (A l.prod) (err y e)‖ ≤ H) ∧
    detCost (Fintype.card ι) Y ≤ D ∧ columnCost (Fintype.card ι) ℓ Y H ≤ W ∧
    detCost (Fintype.card ι) Y ^ 2 *
      (C * (H + B * columnCost (Fintype.card ι) ℓ Y H +
        B * columnCost (Fintype.card ι) ℓ Y H)) < 1

def FinalEquation (A : 𝓞 K → Matrix ι ι ℤ) (M : 𝓞 K) (a : 𝓞 K → ι → ℝ)
    (err : 𝓞 K → 𝓞 K × 𝓞 K → ι → ℝ) (G : Arcs I P) (S : Finset (𝓞 K)) : Prop :=
  ∀ x, ∀ f ∈ primeRow G S x, ∃ z,
    applyReal (A f.1) (a x) - applyReal (A f.2) (a (primeGo G S x f)) =
      column (A M *ᵥ z) + err x f

variable {M : 𝓞 K} {ℓ : ℕ} {W : ℝ}

set_option maxHeartbeats 1200000 in
theorem Network.one_degree (h : Network G S t)
    (hQ : QuotientSpread G t D U) (hU : 0 ≤ U) (hR : Route P S t D ℓ)
    (hA : Substitution A d) (a : 𝓞 K → ι → ℝ) (err : 𝓞 K → 𝓞 K × 𝓞 K → ι → ℝ)
    (hB : FinalBounds A P M ℓ D W err G S)
    (he : FinalEquation A M a err G S) :
    ∃ u : 𝓞 K → ι → ℝ, (∀ x ∈ S, 0 < addOrderOf (residue (u x)) ∧
      (addOrderOf (residue (u x)):ℝ) ≤ (loss d:ℝ) * (U * S.card)^2 ∧
      ‖a x - applyReal (A M) (u x)‖ ≤ W) ∧
      ∀ x ∈ S, ∀ f ∈ primeRow G S x, (∃ z,
        applyReal (A f.1) (u x) - applyReal (A f.2) (u (primeGo G S x f)) = column z) ∧
        applyReal (A f.1) (a x - applyReal (A M) (u x)) - applyReal (A f.2)
          (a (primeGo G S x f) - applyReal (A M) (u (primeGo G S x f))) = err x f := by
  obtain ⟨L,_,_,_,_,_,κ,u,hu,σ,hs⟩ := hA.split
  obtain ⟨b,hb,hmin,hbig⟩ := hR.count
  obtain ⟨Y,C,B,H,hY,hC,hB,hh,hop,hinv,herr,hdet,hcol,hsmall⟩ := hB
  obtain ⟨n,v,w,hv,he'⟩ := terminal_columns hA.colour (M := M) S
    (primeRow G S) (primeGo G S) h.prime h.injective h.row_labels hb
    (fun x hx => hmin.trans (h.row_degree x hx)) hbig a err he herr hA.positive hR.positive
    u hu σ hs hY hC hB hh hop hinv hsmall
  have hv' := h.order_bound hQ hU hR.removal hA.colour hA.positive hA.polynomial v n
    (fun x hx => ⟨(hv x hx).1,(hv x hx).2.1.trans hdet,(hv x hx).2.2.1⟩) (by
      intro x hx f hf
      obtain ⟨z,hz,_⟩ := he' x hx f hf
      exact ⟨z,hz⟩)
  refine ⟨v,fun x hx => ⟨(hv' x hx).1,(hv' x hx).2,?_⟩,?_⟩
  · obtain ⟨ha,hw⟩ := (hv x hx).2.2.2
    rw [ha,add_sub_cancel_left]
    exact hw.trans hcol
  intro x hx f hf
  obtain ⟨z,hz,he''⟩ := he' x hx f hf
  exact ⟨⟨z,hz⟩,remove_central hA.colour M f.2 f.1 _ _ _ _ _ z he'' hz⟩


variable {J : Type} [Fintype J] {F : J → Type} [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]

set_option maxHeartbeats 1600000 in
/-- The final component and denominator do not depend on the
homogeneous degree. We subtract rational columns from the original
coordinates, undoing the accumulated integral corrections z. -/
theorem Network.terminal (h : Network G S t)
    (hQ : QuotientSpread G t D U) (hU : 0 ≤ U) (hR : Route P S t D ℓ)
    (A : ∀ j, 𝓞 K → Matrix (F j) (F j) ℤ) (d : J → ℕ) (hA : ∀ j, Substitution (A j) (d j))
    (a : ∀ j, 𝓞 K → F j → ℝ) (z : ∀ j, 𝓞 K → F j → ℤ)
    (err : ∀ j, 𝓞 K → 𝓞 K × 𝓞 K → F j → ℝ)
    (hB : ∀ j, FinalBounds (A j) P M ℓ D W (err j) G S)
    (he : ∀ j, FinalEquation (A j) M (fun x => a j x + column (z j x)) (err j) G S)
    (B : ℕ) (hcost : ∀ j, (loss (d j):ℝ) * (U*S.card)^2 ≤ B)
    (hprime : ∀ p ∈ P, B < rationalBelow p) :
    ∃ C ⊆ S, 1 ≤ U * C.card ∧
      C.card * (t * (P.card:ℝ)^2 / 2) ≤ ((induced G (fun a => a.1.val) C).card:ℝ) ∧
      ∃ n : ℕ, 0 < n ∧ n ≤ B^Fintype.card J ∧
      ∃ w : ∀ j, 𝓞 K → F j → ℝ,
        (∀ j, ∀ x ∈ C, IntegralOver (n:ℤ) (a j x - w j x) ∧ ‖w j x‖ ≤ W) ∧
        ∀ j, ∀ x q y p, ((x,q),(y,p)) ∈ induced G (fun a => a.1.val) C →
          applyReal (A j q.val) (w j x.val) - applyReal (A j p.val) (w j y.val) =
            err j x.val (q.val,p.val) := by
  let a' (j : J) (x : 𝓞 K) := a j x + column (z j x)
  choose u hu he' using fun j => h.one_degree hQ hU hR (hA j) (a' j) (err j) (hB j) (he j)
  obtain ⟨o,ho⟩ := h.nonempty
  let E := rowEdge S (primeRow G S) (primeGo G S)
  have hlabel (x y p q : 𝓞 K) (hf : E x y p q) :
      y ∈ S ∧ Prime (Ideal.span {p}) ∧ Prime (Ideal.span {q}) ∧
      ∀ _j : J, B < rationalBelow p ∧ B < rationalBelow q := by
    obtain ⟨hx,hf,rfl⟩ := hf
    obtain ⟨hq,hp,_,hy⟩ := h.row_labels x hx (q,p) hf
    exact ⟨hy,h.prime _ hp,h.prime _ hq,fun _ => ⟨hprime _ hp,hprime _ hq⟩⟩
  obtain ⟨n,hn,hnb,hn'⟩ := common_denominator A d (fun j => (hA j).colour) E S o ho u
    (fun _ => B) (fun j x hx => ⟨(hu j x hx).1,
      Nat.cast_le.mp ((hu j x hx).2.1.trans (hcost j))⟩) hlabel
    (fun j x y p q hf => by
      obtain ⟨hx,hf,rfl⟩ := hf
      exact (he' j x hx (q,p) hf).1) M z
  let C := reach G S o
  have hCS : C ⊆ S := Finset.filter_subset _ _
  obtain ⟨hc,hc'⟩ := h.reach_volume ho hR.one hQ
  let w (j : J) (x : 𝓞 K) := a' j x - applyReal (A j M) (u j x)
  refine ⟨C,hCS,hc,hc',n,hn,by simpa using hnb,w,?_,?_⟩
  · intro j x hx
    refine ⟨?_,(hu j x (hCS hx)).2.2⟩
    rw [show a j x - w j x = applyReal (A j M) (u j x) - column (z j x) by
      unfold w a'
      abel]
    exact (hn' x (Finset.mem_filter.mp hx).2).2 j
  intro j x q y p hf
  obtain ⟨hxy,hx,hy⟩ := Finset.mem_filter.mp hf
  obtain ⟨hx',hm,hgo⟩ := prime_row_edge h.row_card x y p q hxy (hCS hx) (hCS hy)
  have hstep := (he' j x.val hx' (q.val,p.val) hm).2
  rw [hgo] at hstep
  exact hstep

end SarnakK.SimLift
