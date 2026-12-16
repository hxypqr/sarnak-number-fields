module

public import SarnakK.DetectKDirectionPath

/-! # A common polynomial budget for the group laws and interpolation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


open MvPolynomial

theorem height_of_product {I : Type} {p : MvPolynomial I ℚ} (hp : PolySize s M p)
    {b : ℕ} (hb : coeffProduct p ∣ b) : Height b s p := by
  refine ⟨hp.degree,?_⟩
  intro a ha
  let q := p.coeff a
  have hd : Denom q.den (algebraMap ℚ ℝ q) := ⟨q.num,by
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ ℝ) q.den_mul_eq_num⟩
  exact hd.enlarge ((coeffProduct_dvd p a ha).trans hb)

theorem law_den (A : X.CentralData s M) (hr : Fintype.card X.I ≤ r) (hm : 0 < M) :
    ∃ D ≤ M^(clearExponent r s), Laws D s X.coord := by
  choose p hp ep using fun i => (A.law.formula i).1
  choose q hq eq using fun i => (A.law.formula i).2
  let f i := coeffProduct (p i) * coeffProduct (q i)
  let D := (s+1)^r + (s+1)^(r+r)
  have hf (i) : f i ≤ M^D := by
    unfold D
    rw [pow_add]
    exact Nat.mul_le_mul (coeffProduct_le (hp i) hr hm)
      (coeffProduct_le (hq i) (by rw [Fintype.card_sum]; omega) hm)
  have hd (i) : f i ∣ ∏ j, f j := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  refine ⟨∏ i, f i,?_,?_,fun i => congrFun A.law.zero _,?_,?_⟩
  · calc
      _ ≤ ∏ _ : X.I, M^D := Finset.prod_le_prod (fun i _ => hf i)
      _ ≤ _ := by
        rw [Finset.prod_const,Finset.card_univ,← pow_mul,mul_comm D]
        exact Nat.pow_le_pow_right hm ((Nat.mul_le_mul_right D hr).trans (Nat.le_add_left _ _))
  · exact Finset.prod_pos fun _ _ => Nat.mul_pos (coeffProduct_pos _) (coeffProduct_pos _)
  · intro i
    exact ⟨_,⟨p i,height_of_product (hp i) ((dvd_mul_right _ _).trans (hd i)),fun _ => rfl⟩,ep i⟩
  intro i
  exact ⟨_,⟨q i,height_of_product (hq i) ((dvd_mul_left _ _).trans (hd i)),fun _ => rfl⟩,eq i⟩

structure Control {X : PolynomialSpace e} {s M : ℕ} (_A : X.CentralData s M) (B : ℕ) : Prop where
  two : 2 ≤ B
  height : M ≤ B
  cardinal : Fintype.card X.I ≤ B
  degree : s+1 ≤ B
  law : lawCost (Fintype.card X.I) s M ≤ B
  blend : blendNorm s ≤ B
  denominator : blendDen s ≤ B
  laws : ∃ D ≤ B, Laws D s X.coord

def price (s r : ℕ) :=
  1+r+(s+1)+lawExponent s r+blendNorm s+blendDen s+clearExponent r s

theorem price_tower {u : ℕ → ℕ} (hu : TowerBound u) :
    TowerBound (fun n => price s (u n)) := by
  have h : TowerBound (fun n => lawExponent s (u n)) :=
    (((TowerBound.const s).mul (hu.add hu)).add (TowerBound.const 2)).add (TowerBound.const s)
  have h' : TowerBound (fun n => clearExponent (u n) s) :=
    (TowerBound.const 1).add (hu.mul (((TowerBound.const _).variable_pow hu).add
      ((TowerBound.const _).variable_pow (hu.add hu))))
  exact ((((((TowerBound.const 1).add hu).add (TowerBound.const _)).add h).add
    (TowerBound.const _)).add (TowerBound.const _)).add h'

theorem Control.mono (h : Control A B) (hb : B ≤ P) : Control A P := by
  obtain ⟨D,hD,hL⟩ := h.laws
  exact ⟨h.two.trans hb,h.height.trans hb,h.cardinal.trans hb,h.degree.trans hb,
    h.law.trans hb,h.blend.trans hb,h.denominator.trans hb,⟨D,hD.trans hb,hL⟩⟩

theorem control (A : X.CentralData s M) (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M) :
    Control A (M^price s r) := by
  have hp : 0 < M := by omega
  have hh : M ≤ M^price s r := Nat.le_self_pow (by unfold price; omega) _
  obtain ⟨D,hD,hL⟩ := law_den A hr hp
  refine ⟨hm.trans hh,hh,hr.trans ((exp_dom hm _).trans ?_),
    (exp_dom hm _).trans ?_,(law_cost_le_power hm).trans ?_,
    (exp_dom hm _).trans ?_,(exp_dom hm _).trans ?_,⟨D,hD.trans ?_,hL⟩⟩
  all_goals apply Nat.pow_le_pow_right hp
  all_goals unfold price
  all_goals try omega
  have hl : lawExponent s (Fintype.card X.I) ≤ lawExponent s r := by
    unfold lawExponent
    gcongr
  omega

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
