module

public import SarnakK.MixedKKaiFrames

/-!
# Resolving units and extracting many paired integral strips
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

variable {e : Coordinates K} {W : 𝓞 K → ℂ} {I J T D : Ideal (𝓞 K)}
  {a b u ε : 𝓞 K} {E U : Finset (𝓞 K)} {L : ℝ} {j : ℕ}

theorem gram_matched (h : 0 < gramScale e N W I J) : Matched I J := by
  obtain ⟨_,_,D,_,_,x,_,y,_,hx,hy,he,he'⟩ := exists_factor h
  exact ⟨D,x,y,hx,hy,he,he'⟩

theorem partner_strip (e : Coordinates K) (hl : 1 ≤ L) {v w : ℝ} (hv : 0 < v)
    (hvw : v < w) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ {I J T : IdlK} {a b : 𝓞 K},
      Balanced L I T a → Balanced L J T b → ∀ W : 𝓞 K → ℂ,
        saving N v < gramScale e N W I J →
          ∃ b' : 𝓞 K, b' ≠ 0 ∧ J*T = Ideal.span {b'} ∧
            LargeStrip e N I T a b' C (saving N w) (paired W) := by
  obtain ⟨C,hC,k,hk⟩ := gram_cover e hl
  refine ⟨C,hC,?_⟩
  filter_upwards [hk,packed e,ceiling_bound e,logN_tendsto.eventually (eventually_ge_atTop 0),
    saving_once hv hvw (k+1)] with N hh hp h hL hs I J T a b ha hb W hg
  have hc := hh.2 ha hb
  have hg' := (hs.trans (show saving N v / 5 ≤ saving N v by
    linarith [saving_pos N v])).trans_lt hg
  obtain ⟨j,ε,hε,hh'⟩ := one_strip ha hb hc hp h hL hh.1 hg'
  have hε' := hc.units ε hε
  refine ⟨ε*b,mul_ne_zero hε'.ne_zero hb.nz,?_,j,?_⟩
  · rw [← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr hε',
      ← Ideal.one_eq_top,one_mul,hb.ideal]
  have h₀ := largeStrip_of_size ha.ne_zero (saving_pos N w).le hh'
  rw [stripTest,width,← mul_div_assoc]
  exact h₀

theorem strip_second (e : Coordinates K) {v w : ℝ} (hv : 0 < v) (hw : w < 1)
    (hvw : v < w) :
    ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ W : 𝓞 K → ℂ, (∀ x, ‖W x‖ ≤ 1) → SecondWitness e N W v →
        Family (saving N w) (fun I : IdlK => StripTwo e N I w L C W) := by
  obtain ⟨u,hvu,huw⟩ := exists_between hvw
  obtain ⟨L,hl,ha⟩ := balanced_pair e
  obtain ⟨C,hc,hex⟩ := partner_strip e hl hv hvu
  refine ⟨L,C,hl,hc,?_⟩
  have hu := hv.trans hvu
  filter_upwards [strip_location e (zero_le_one.trans hc) (zero_lt_one.trans_le hl)
    hu (huw.trans hw) huw,second_width e,eventually_gt_atTop 0,weaker hv hvw,
    weaker hu huw,hex] with N hloc hwidth hn hδ hδ' h₀ W hW h
  obtain ⟨D,hD,F,hF,hcard,hrow⟩ := h
  refine ⟨D,hD,F,(mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg D)).trans_lt hcard,
    fun I hi => ?_⟩
  obtain ⟨hi₁,hi₂,G,_,hG,hp⟩ := hrow I hi
  have hi' := (mem_window.mp (hF hi)).1
  obtain ⟨T,a,ha,hb⟩ := ha I hi'
  have hne : 0 < (G.card:ℝ) := (mul_pos (saving_pos N v) (positive_weight hi')).trans hG
  obtain ⟨J₀,hJ₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hne)
  have hr := hwidth W I J₀ ((saving_pos N v).trans (hp J₀ hJ₀).2.2)
  have hh (J : IdlK) (hJ : J ∈ G) :
      ∃ b : 𝓞 K, b ≠ 0 ∧ J*T = Ideal.span {b} ∧ Narrow e N I w a ∧ Narrow e N I w b ∧
        LargeStrip e N I T a b C (saving N w) (paired W) := by
    have hg := (hp J hJ).2.2
    obtain ⟨b,hb⟩ := hb J (gram_matched ((saving_pos N v).trans hg))
    obtain ⟨b',hn',he,hs⟩ := h₀ ha hb W hg
    have hm : b' ∈ T := Ideal.dvd_span_singleton.mp ⟨J,he.symm.trans (mul_comm ..)⟩
    obtain ⟨S,hS,hsize,hv'⟩ := strip_card (paired_bound hW) hs
    refine ⟨b',hn',he,?_,?_,hs.weaken hi' hn hδ'⟩
    · exact hloc hi' hr ha.bound hS hsize a ha.mem
        (fun y hy => ⟨(hv' y hy).1,(hv' y hy).2.1⟩)
    exact hloc hi' hr ha.bound hS hsize b' hm
      (fun y hy => ⟨(hv' y hy).1,(hv' y hy).2.2⟩)
  obtain ⟨_,_,_,ha',_⟩ := hh J₀ hJ₀
  have hi₀ := (exists_factor ((saving_pos N v).trans (hp J₀ hJ₀).2.2)).1
  refine ⟨hi₁,hi₂,hi₀,hr,T,a,ha,ha',G,
    (mul_le_mul_of_nonneg_right hδ (positive_weight hi').le).trans_lt hG,fun J hJ => ?_⟩
  obtain ⟨b,hne,he,_,hb',hs⟩ := hh J hJ
  exact ⟨b,hne,he,hb',hs⟩

end SarnakK.PrimeClasses.Kai.Vaughan
