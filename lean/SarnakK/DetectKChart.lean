module

public import SarnakK.DetectKProduct

/-!
# A global second-kind chart and its integral lattice
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M n : ℕ} (A : X.CentralData s M)

local notation "r" => Fintype.card X.I
local notation "ord" => X.arrangement

theorem product_fill (hg : X.ExactGrid) (x : X.G) (hn : n ≤ r) :
    ∃ v, (x ∈ X.lattice → ∀ i, ∃ z : ℤ, v i = (z:ℝ)) ∧
      ∀ i, (ord i).val < n → X.coord (A.partialProduct v n) i = X.coord x i := by
  induction n with
  | zero => exact ⟨0,fun _ _ => ⟨0,by simp⟩,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := ih (by omega)
    let j := X.arrangement.symm ⟨n,hn⟩
    have hj : (ord j).val = n := congrArg Fin.val (X.arrangement.apply_symm_apply _)
    let w := Function.update v j (X.coord x j - X.coord (A.partialProduct v n) j)
    have hw (i : X.I) (hi : (ord i).val < n) : w i = v i :=
      Function.update_of_ne (by rintro rfl; omega) _ _
    have hs := A.product_agree (n := n) (by omega) hw
    refine ⟨w,?_,?_⟩
    · intro hx i
      by_cases hi : i = j
      · obtain ⟨a,ha⟩ := (hg x).mp hx j
        obtain ⟨b,hb⟩ := (hg _).mp (A.product_mem hg (n := n) (by omega) (hv hx)) j
        exact ⟨a-b,by rw [hi,show w j = _ from Function.update_self ..,ha,hb,Int.cast_sub]⟩
      rw [show w i = _ from Function.update_of_ne hi _ _]
      exact hv hx i
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|heq
    · rw [A.product_previous w hn i hlt,hs,he i hlt]
    have hi' : i = j := X.arrangement.injective (Fin.ext (heq.trans hj.symm))
    rw [hi',A.product_last w hn,hs]
    change X.coord (A.partialProduct v n) j + w j = X.coord x j
    rw [show w j = _ from Function.update_self ..,add_sub_cancel]

def chart (hg : X.ExactGrid) : (X.I → ℝ) ≃ X.G :=
  Equiv.ofBijective (fun v => A.partialProduct v r) (by
    constructor
    · intro v w he
      exact funext fun i => A.product_recover (v := v) (w := w) le_rfl
        (fun j _ => congrArg (fun x => X.coord x j) he) i (ord i).isLt
    intro x
    obtain ⟨v,_,he⟩ := A.product_fill hg x le_rfl
    exact ⟨v,X.coord.injective (funext fun i => he i (ord i).isLt)⟩)

theorem chart_grid (hg : X.ExactGrid) (v : X.I → ℝ) :
    A.chart hg v ∈ X.lattice ↔ ∀ i, ∃ n : ℤ, v i = n := by
  refine ⟨fun hx => ?_,A.product_mem hg le_rfl⟩
  obtain ⟨w,hw,he⟩ := A.product_fill hg (A.chart hg v) le_rfl
  have hw' := hw hx
  have h : A.chart hg w = A.chart hg v := X.coord.injective (funext fun i => he i (ord i).isLt)
  rwa [← (A.chart hg).injective h]

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
