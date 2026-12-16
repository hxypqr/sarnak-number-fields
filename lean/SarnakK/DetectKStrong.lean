module

public import SarnakK.DetectKBranches

/-! # Quantitative degree descent through a differenced square orbit -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

variable {G : Type} [Group G] {C : Model G I} {S : Scheme C}
    {x y z : G} {a : I → ℤ} {w : I ⊕ I → ℤ} {f : ℕ → G}
    {D : Chart (S.V 1) (S.V 2) B H}

namespace Scheme
open Layers Layers.Box
open scoped ComplexConjugate
variable {ψ : G → ℂ} {E : ℕ}

theorem orbit_bias (hf : f ∈ S.F.poly.H 0) (hz : z ∈ S.periods ψ) (x : G) (m : ℕ) :
    joint x ψ ∘ Layers.Box.orbit f m x z = correlate (ψ ∘ f) m := by
  funext n
  simp only [Function.comp_apply,joint,Layers.Box.orbit,correlate,← mul_assoc,mul_inv_cancel,one_mul]
  rw [hz.2.1 _ (S.start (value hf _))]

def liftCost (s c r : ℕ) := tileCost c r (s+1)+c*r+(r+5)^r+2

theorem lift_tower (s c : ℕ) {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => liftCost s c (u n)) :=
  (((tile_tower c (s+1) hu).add ((TowerBound.const c).mul hu)).add
    ((hu.add (TowerBound.const 5)).variable_pow hu)).add (TowerBound.const 2)

theorem lift_ge (B s c r : ℕ) : B ≤ B^liftCost s c r :=
  Nat.le_self_pow (by unfold liftCost; omega) _

def stepCost (s c : ℕ) (R E : ℕ → ℕ) (r : ℕ) :=
  liftCost s c r * (c+9) * R (r+r) * (4*r+2) * matrixCost c r * E r

theorem step_managed (s c : ℕ) {R E : ℕ → ℕ} (hR : Managed R) (hE : Managed E) :
    Managed (stepCost s c R E) := by
  constructor
  · intro u hu
    exact (((((lift_tower s c hu).mul (TowerBound.const _)).mul (hR.1 _ (hu.add hu))).mul
      (((TowerBound.const 4).mul hu).add (TowerBound.const 2))).mul (matrix_tower hu c)).mul
      (hE.1 u hu)
  intro r
  have := hR.2 (r+r)
  have := hE.2 r
  unfold stepCost liftCost matrixCost
  positivity

theorem square_price (hb : 11 ≤ B) (hp : B ≤ P) (c : ℕ) :
    48*B^2 ≤ P^(c+9) ∧ 16*B^2 ≤ P^(c+9) ∧ 1536*B^4 ≤ P^(c+9) ∧
    2*P^(c+1) ≤ P^(c+9) ∧ 2*B ≤ P^(c+9) := by
  have hB : B^2 ≤ B^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have ht : 1536*B^4 ≤ P^(c+9) := by
    have he : 1536 ≤ P^4 := (by norm_num : 1536 ≤ 11^4).trans (Nat.pow_le_pow_left (hb.trans hp) _)
    apply (Nat.mul_le_mul he (Nat.pow_le_pow_left hp 4)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hu : 2*P^(c+1) ≤ P^(c+9) := by
    apply (Nat.mul_le_mul_right _ (by omega : 2 ≤ P)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨(Nat.mul_le_mul (by decide) hB).trans ht,(Nat.mul_le_mul (by decide) hB).trans ht,
    ht,hu,(Nat.mul_le_mul_left _ (hp.trans (Nat.le_self_pow (by omega) _))).trans hu⟩

theorem selection_price {W : ℕ} (hw : 11 ≤ W) (hh : 1536*B^4 ≤ W) :
    1536*B^4*(2*W+1)^(r+r) ≤ W^(4*r+2) := by
  have ht : 2*W+1 ≤ W^2 := by nlinarith
  refine (Nat.mul_le_mul hh (Nat.pow_le_pow_left ht _)).trans ?_
  rw [← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem square_many (hd : 0 < d) (hr : Fintype.card I ≤ r)
    (hb : 11 ≤ B) (hr' : r+1 ≤ B) (hp : B ≤ P)
    (hy : P^(c+9) ≤ M) (ih : Inverse s d (c*2) (r+r) E) (hl : M^E ≤ L)
    (hy' : M ≤ L) (hw : S.Weight s c B)
    (hf : f ∈ S.F.poly.H 0) (h₀ : f 0 = 1) (h : S.Observable (d+1) c B ψ)
    (hs : S.Strong (d+1) ψ) (hh : Large L B (ψ ∘ f))
    {g b : ℕ → G} (hz : ∀ m, b m ∈ S.periods ψ) (he : ∀ m, f 1^m*b m = g m)
    (hg : ∀ m, g m ∈ S.F.H 1) (hg' : ∀ m, ‖C.log (g m)‖ ≤ (P:ℝ)) :
    ∃ A ⊆ Finset.range L, L ≤ 1536*B^4*A.card ∧ ∀ m ∈ A,
      S.square.Witness d L (M^E) (Layers.Box.orbit f m (g m) (b m)) := by
  have hv (n : ℕ) := S.start (value hf n)
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := square_price hb hp c
  obtain ⟨A,ha,ha',ha''⟩ := many (by omega) (h₁.trans (hy.trans hy'))
    (fun n => h.unit _ (hv n)) hh
  refine ⟨A,ha,ha',?_⟩
  intro m hm
  have hsp := (hw.mono hp le_rfl).bounds
  have hsq := (h.mono hp le_rfl (by omega)).square hsp hd hs (hg m) (hg' m)
  have hsize := h₄.trans hy
  refine ih M L (by omega) (by omega) hl S.square (by
    rw [Fintype.card_sum]; exact Nat.add_le_add hr hr)
    (hw.square.mono (by omega) le_rfl) _ (polynomial hf hv (hv 1) (hg m) (hz m).1
      (first_linear hf h₀) (he m)) _ (hsq.mono (h₃.trans hy) le_rfl (by omega)) ?_
  rw [orbit_bias hf (hz m)]
  exact (ha'' m hm).raise (by positivity) (h₂.trans hy)

set_option maxHeartbeats 800000 in
theorem strong_step (hd : 0 < d) (h : Uniform s d (c*2)) : StrongBranch s (d+1) c := by
  obtain ⟨R,hR,ih⟩ := h
  obtain ⟨E,hE,hstep⟩ := pair_step d
  refine ⟨stepCost s c R E,step_managed s c hR hE,?_⟩
  intro r B L hb hr hl G I _ _ C S hi hw f hf h₀ hsmall ψ hψ hs hh
  let P := B^liftCost s c r
  let Y := P^(c+9)
  let W := Y^R (r+r)
  let M := W^(4*r+2)
  let T := M^matrixCost c r
  have hB : 0 < B := by omega
  have hp : B ≤ P := lift_ge B s c r
  have hy : P ≤ Y := Nat.le_self_pow (by omega) _
  have hW : Y ≤ W := Nat.le_self_pow (hR.2 _).ne' _
  have hm : W ≤ M := Nat.le_self_pow (by omega) _
  have ht : M ≤ T := Nat.le_self_pow (by unfold matrixCost; omega) _
  have eq : B^stepCost s c R E r = T^E r := by
    rw [stepCost,pow_mul B _ (E r),pow_mul B _ (matrixCost c r),pow_mul B _ (4*r+2),
      pow_mul B _ (R (r+r)),pow_mul B _ (c+9)]
  rw [eq] at hl ⊢
  have hL : T ≤ L := (Nat.le_self_pow (hE.2 _).ne' _).trans hl
  obtain ⟨D⟩ := chart hi hw.bounds.two (S.down (Nat.le_succ 1)) (hw.short _) (hw.short _)
  obtain ⟨q,hq,hq',g,z,hz,he,hg,hg',hx⟩ :=
    lift_powers D hw hψ hi (by omega) (S.start (value hf 1))
  have hgp (m : ℕ) : ‖C.log (g m)‖ ≤ (P:ℝ) :=
    (hg' m).trans (Nat.cast_le.mpr (Nat.pow_le_pow_right hB (by unfold liftCost; omega)))
  obtain ⟨A,ha,ha',ha''⟩ := square_many hd hi hb hr hp le_rfl (ih _)
    (hm.trans (ht.trans hL)) (by omega) hw hf h₀ hψ hs hh hz he hg hgp
  obtain ⟨w,hws,hw',A',ha₁,ha₂,ha₃⟩ := select_character
    (by rw [Fintype.card_sum]; exact Nat.add_le_add hi hi : Fintype.card (I ⊕ I) ≤ r+r)
    (by omega) ha' ha''
  have hprice := selection_price (r := r) (by omega : 11 ≤ W)
    ((square_price hb hp c).2.2.1.trans hW)
  have hbM : B ≤ M := by omega
  have hhM : dualHeight r B ≤ M := (Nat.pow_le_pow_right hB
    (by unfold liftCost; omega : (r+5)^r ≤ liftCost s c r)).trans (by omega)
  have hqM : q ≤ M := hq'.trans ((Nat.pow_le_pow_right hB
    (by unfold liftCost; omega : c*r ≤ liftCost s c r)).trans (by omega))
  obtain ⟨b,hb₁,hb₂,κ,hκ,hκ',hκ''⟩ := matrix_bounds D hw.bounds hi (by omega : r ≤ M)
    hbM hhM (fun i => (hws i).trans hm) hq hqM (hsmall.trans (Nat.cast_le.mpr hbM))
  exact hstep r T L (by omega) (by omega) hl S hi B _ q b W
    (by omega) (hhM.trans ht) hq (hqM.trans ht) hb₁ (hm.trans ht)
    ((Nat.mul_le_mul_left b hm).trans hb₂) D f hf h₀ g z hg he (hx.mono (by omega))
    A' (ha₁.trans ha) (ha₂.trans (Nat.mul_le_mul_right _ (hprice.trans ht)))
    w hws hw' ha₃ κ hκ hκ' hκ''

end Scheme

end SarnakK.PrimeTransfer.MarkWave.OneParameter
