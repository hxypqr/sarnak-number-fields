module

public import SarnakK.MarkWaveSubgroupModel
public import SarnakK.RaisingBridgePolyCode

/-!
# Finite codes for embedded polynomial trajectory groups

An embedding polynomial for each ambient output and a degree for
each input suffice. Padding unused inputs by zero permits a single
alphabet for all subgroup dimensions, including dimension zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev Hecke MvPolynomial
open scoped Classical BigOperators

abbrev SubgroupCode (I : Type) (s b : ℕ) :=
  (Fin b → Fin (s+1)) × (I → PolyCode (Fin b) s b)

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s b m m' : ℕ} {U : Flag e S d k s}

theorem grade_bound (U : Flag e S d k s) (j : U.space.I) : U.space.degree j ≤ s := by
  rcases j with i|j
  · exact U.base_bound i
  exact U.bound j

namespace SubgroupModel

def Codes (y : SubgroupModel U m) (a : SubgroupCode U.space.I s b) : Prop :=
  ∃ σ : y.V.space.I ↪ Fin b,
    (∀ j, (a.1 (σ j)).val = y.V.space.degree j) ∧
    ∀ i, ∃ p, ∃ h : PolySize s b p, h.code = a.2 i ∧ ∀ z : Fin b → ℝ,
      U.space.coord (y.ι (y.V.space.coord.symm (z ∘ σ))) i = p.eval₂ (algebraMap ℚ ℝ) z

theorem codes (y : SubgroupModel U m) (hm : m ≤ b) : ∃ a : SubgroupCode U.space.I s b, y.Codes a := by
  obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le (α := y.V.space.I) (β := Fin b)
    (by rw [Fintype.card_fin]; exact y.V.card.trans hm)
  let w (i : y.V.space.I) : Fin (s+1) :=
    ⟨_,Nat.lt_succ_of_le (y.V.grade_bound i)⟩
  choose p hp he using y.graded_ι
  let P i := rename σ (p i)
  have hP (i) : PolySize s b (P i) :=
    ((hp i).mono le_rfl hm).inject σ.injective (y.arithmetic.pos.trans_le hm)
  refine ⟨(Function.extend σ w (fun _ => 0),fun i => (hP i).code),σ,?_,?_⟩
  · intro j
    exact congrArg Fin.val (σ.injective.extend_apply w _ j)
  intro i
  refine ⟨P i,hP i,rfl,fun z => ?_⟩
  rw [he,Equiv.apply_symm_apply]
  exact (eval₂_rename _ _ _ _).symm

theorem Codes.transfer {y : SubgroupModel U m} {y' : SubgroupModel U m'}
    {a : SubgroupCode U.space.I s b} (hy : y.Codes a) (hy' : y'.Codes a)
    {f : 𝓞 K → y.H} (hf : f ∈ y.T.paths) :
    ∃ f' ∈ y'.T.paths, ∀ t, y.ι (f t) = y'.ι (f' t) := by
  obtain ⟨σ,hw,hp⟩ := hy
  obtain ⟨τ,hw',hp'⟩ := hy'
  let z (v : 𝓞 K) : Fin b → ℝ := Function.extend σ (y.V.space.coord (f v)) (fun _ => 0)
  have hz (v) : z v ∘ σ = y.V.space.coord (f v) :=
    funext (σ.injective.extend_apply (y.V.space.coord (f v)) (fun _ => 0))
  have h₁ (j : Fin b) : (Terms.monomials e (a.1 j).val).Spans (fun v => z v j) := by
    by_cases hj : ∃ i, σ i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [hw]
      have h₂ : (fun v => z v (σ i)) = fun v => y.V.space.coord (f v) i :=
        funext fun v => congrFun (hz v) i
      rw [h₂]
      exact (y.V.space.graded f).mp hf i
    have he : (fun v => z v j) = fun _ => (0:ℝ) :=
      funext fun _ => Function.extend_apply' _ _ _ hj
    rw [he]
    exact Terms.monomial_constant e _ _
  let f' (v : 𝓞 K) := y'.V.space.coord.symm (z v ∘ τ)
  refine ⟨f',?_,?_⟩
  · apply (y'.V.space.graded f').mpr
    intro j
    rw [← hw']
    simp only [f',Equiv.apply_symm_apply,Function.comp_apply]
    exact h₁ _
  intro t
  apply U.space.coord.injective
  funext i
  obtain ⟨p,h,he,hv⟩ := hp i
  obtain ⟨q,h',he',hv'⟩ := hp' i
  have hu := hv (z t)
  rw [hz,Equiv.symm_apply_apply,h.code_eq h' (he.trans he'.symm)] at hu
  exact hu.trans (hv' _).symm

end SubgroupModel
end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
