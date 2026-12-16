module

public import SarnakK.DetectKLineBudget

/-! # Reduction of horizontal detection to the one-parameter case -/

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

open Central
local notation "dK" => Module.finrank ℚ K
variable {N R W : ℕ} {U : Slice A}

theorem LineEstimate.horizontal (h : LineEstimate e s) : Estimate e s := by
  obtain ⟨D,hD,_,h⟩ := h
  obtain ⟨E,hE,hp⟩ := Weyl.line_progression e s
  let C := fun r => lineCost dK r (D r)
  refine ⟨fun r => C r*(E+E+1),?_,?_,?_⟩
  · intro u hu
    exact (lineCost_tower dK hu (hD u hu)).mul (TowerBound.const _)
  · intro r
    exact Nat.mul_pos (by unfold C lineCost; omega) (Nat.succ_pos _)
  intro r B L hB hL X M A hg hc hr U hu hZ f hf hmem ψ m ht hh
  let P := B^C r
  let R := P^E
  let W := (8*B)^D r
  rw [pow_mul] at hL ⊢
  obtain ⟨h₁,h₂,h₃⟩ := line_budget dK r (D r) hB
  have h₄ : 8*B ≤ P := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h₁
  have hb := hc.pos
  have h₅ : 2 ≤ P := by omega
  have h₆ : 0 < P := by omega
  have h₇ : P ≤ R := Nat.le_self_pow hE.ne' _
  have h₈ : R ≤ P^(E+E+1) := Nat.pow_le_pow_right h₆ (by omega)
  have h₉ : 0 < R := h₆.trans_le h₇
  have hl := h₉.trans_le (h₈.trans hL)
  obtain ⟨N,hN,hb',hl'⟩ := line_length hb h₁ hL
  have hn : 0 < N := h₉.trans_le hN
  have hw : W ≤ N := h₂.trans (h₇.trans hN)
  have hk : 8*B*(labels U W).card ≤ P :=
    (Nat.mul_le_mul_left _ (labels_card U W hr)).trans h₃
  have hB' : B ≤ 8*B := by omega
  rw [← cube_average] at hh
  have hgood := Weyl.good_lines e (ψ ∘ f) (fun _ => ht.unit _) hl h₉ hn hb hb' hh
  have hhit (x v : 𝓞 K) (hit : (↑(8*B:ℕ):ℝ)⁻¹ ≤ ‖Weyl.lineMean N (ψ ∘ f) x v‖) :
      ∃ k ∈ labels U W, ∀ j, 0 < j → j ≤ s →
        Transport.Recurrence.Near (Weyl.jet s j (χ A k ∘ f) x v) (W/(N:ℝ)^j) := by
    obtain ⟨k,hk',hk'',ho⟩ := h r (8*B) N (hB.trans hB') hw A hg (hc.mono hB') hr
      U (hu.mono hB') hZ _ (path_ray hf x v) (fun _ => hmem _) ψ m (ht.mono hB') hit
    exact ⟨k,labels_mem.mpr ⟨hk',hk''⟩,ho⟩
  obtain ⟨k,hk',hline⟩ := hgood.select (d := s) hl h₉ (labels U W) (fun k => χ A k ∘ f)
    hk h₂ hhit
  obtain ⟨hsize,hchar⟩ := labels_mem.mp hk'
  obtain ⟨d,_,hd,_,hspan⟩ := hchar.direction hu hr hc.two hf hmem
  have hbig : W ≤ P^(E+E+1) := h₂.trans (h₇.trans h₈)
  have hprog := hp P L R N h₅ (h₈.trans hL) le_rfl hN hl' _ (hspan.raise hd) hline
  exact ⟨k,fun i => (hsize i).trans hbig,hchar,hprog.mono h₉ h₈⟩

theorem LineEstimate.central (h : LineEstimate e s) : CentralEstimate e s := h.horizontal.central

theorem LineEstimate.graphs (h : LineEstimate e s) : Lifting.Bundle.Flag.GraphDetection e s :=
  h.horizontal.graphs

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
