module

public import SarnakK.MarkWaveSubgroupCode
public import SarnakK.HeckeBridgeDetections

/-!
# A finite uniform subgroup list from pointwise detection

A representative is retained for each inhabited polynomial code.
All trajectories with that code have the same embedded path space,
so the selection is independent of the signal and its factorization.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s b m m' L Q : ℕ} {U : Flag e S d k s}

def listCost (s b k : ℕ) : ℕ :=
  (s+1)^b * (((2*b+1)*(b+1))^((s+1)^b))^k

theorem listCost_tower {s b k : ℕ → ℕ} (hs : TowerBound s) (hb : TowerBound b)
    (hk : TowerBound k) : TowerBound (fun n => listCost (s n) (b n) (k n)) := by
  have h₁ := TowerBound.const 1
  have ha := variable_power (hs.add h₁) hb
  have ht := (((TowerBound.const 2).mul hb).add h₁).mul (hb.add h₁)
  exact ha.mul (variable_power (variable_power ht ha) hk)

theorem code_count {I : Type} [Fintype I] (hk : Fintype.card I ≤ k) (s b : ℕ) :
    Fintype.card (SubgroupCode I s b) ≤ listCost s b k := by
  simp only [SubgroupCode,PolyCode,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,listCost]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hk)

theorem SubgroupModel.Codes.detect {y : SubgroupModel U m} {y' : SubgroupModel U m'}
    {a : SubgroupCode U.space.I s b} (hy : y.Codes a) (hy' : y'.Codes a)
    {g : 𝓞 K → G} (hg : y.Detects L Q g) : y'.Detects L Q g := by
  obtain ⟨ε,hε,γ,hγ,f,hf,hs,hr,he⟩ := hg
  obtain ⟨f',hf',hi⟩ := hy.transfer hy' hf
  exact ⟨ε,hε,γ,hγ,f',hf',hs,hr,fun t => (he t).trans (by rw [hi])⟩

theorem finite_list (U : Flag e S d k s) (b : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (m : I → ℕ) (y : ∀ j, SubgroupModel U (m j)),
      Fintype.card I ≤ listCost s b k ∧ (∀ j, m j ≤ b) ∧
      ∀ {L Q : ℕ} (g : 𝓞 K → G) {a : ℕ}, a ≤ b →
      ∀ z : SubgroupModel U a, z.Detects L Q g → ∃ j, (y j).Detects L Q g := by
  let fits (c : SubgroupCode U.space.I s b) := ∃ a ≤ b, ∃ y : SubgroupModel U a, y.Codes c
  let I := {c : SubgroupCode U.space.I s b // fits c}
  let m (i : I) := i.property.choose
  let y (i : I) : SubgroupModel U (m i) := i.property.choose_spec.2.choose
  refine ⟨I,inferInstance,m,y,(Fintype.card_subtype_le _).trans (code_count U.card s b),
    fun i => i.property.choose_spec.1,?_⟩
  intro L Q g a ha z hz
  obtain ⟨c,hc⟩ := z.codes ha
  let i : I := ⟨c,a,ha,z,hc⟩
  exact ⟨i,hc.detect i.property.choose_spec.2.choose_spec hz⟩

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
