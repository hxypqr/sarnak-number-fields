module

public import SarnakK.RadialSlice

/-!
# Smooth weights near the identity in mixed space

Both the shape of the neighbourhood and the permitted variation of
absolute norm are chosen before the weight.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set Topology Filter
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

theorem prime_bump {U : Set V} (hU : U ∈ 𝓝 (1 : V))
    {r R : ℝ} (hr : r < 1) (hR : 1 < R) :
    ∃ W : C(V, ℂ), HasCompactSupport W ∧ ContDiff ℝ ∞ W ∧
      (∀ z, W z ≠ 0 → z ∈ U ∧ mixedEmbedding.norm z ∈ Icc r R) ∧
      (∀ z, 0 ≤ (W z).re) ∧ 0 < (W 1).re := by
  have hn : mixedEmbedding.norm ⁻¹' Ioo r R ∈ 𝓝 (1 : V) := by
    apply (mixedEmbedding.continuous_norm K).continuousAt.preimage_mem_nhds
    rw [map_one]
    exact Ioo_mem_nhds hr hR
  obtain ⟨f,hs,hc,hd,hf,h1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (inter_mem hU hn)
  have hw : ContDiff ℝ ∞ (fun z => (f z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hd
  let W : C(V, ℂ) := ⟨fun z => (f z : ℂ),hw.continuous⟩
  have hsub : Function.support W ⊆ tsupport f := by
    intro z hz
    apply subset_tsupport
    intro he
    apply hz
    change (f z : ℂ) = 0
    rw [he,Complex.ofReal_zero]
  refine ⟨W,hc.mono' hsub,hw,?_,fun z => (hf (mem_range_self z)).1,?_⟩
  · intro z hz
    have hx := hs (hsub hz)
    exact ⟨hx.1,hx.2.1.le,hx.2.2.le⟩
  · change 0 < f 1
    exact zero_lt_one.trans_eq h1.symm

end SarnakK.Hecke
