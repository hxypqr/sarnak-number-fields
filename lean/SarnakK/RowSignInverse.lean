module

public import SarnakK.RowSignHeight

/-!
# An explicit growth envelope for the one-dimensional inverse theorem
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField Filter PrimeTransfer PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

open Hecke

/-- A deliberately coarse elementary bound. The exponent is fixed at each
Gowers order. No power of the box length occurs in this bound. -/
def inverseBound (C z : ℕ) : ℕ := 2 ^ (2 ^ ((z+2)^C))

theorem inverseBound_pos (C z : ℕ) : 0 < inverseBound C z := by
  unfold inverseBound
  positivity

theorem inverseBound_tower {z : ℕ → ℕ} (hz : TowerBound z) (C : ℕ) :
    TowerBound (fun n => inverseBound C (z n)) :=
  (((hz.add (TowerBound.const 2)).pow C).exp).exp

/-- Quantitative coordinate form of the external interval input.

The reference for the inverse step is Leng--Sah--Sawhney,
arXiv:2402.17994v3, Theorem 1.2, at accuracy 1/(z+2).
This formulation also includes the change of origin to [0,N),
normalization of the observable, passage to a finite list of rational
Mal'cev presentations and a bound for the displacement polynomial
on the unit box. The reference and these coordinate conversions are
assumptions of this reduction. -/
def QuantitativeInverseAt (Ψ : Presentation → ℕ → Prop) (s : ℕ) : Prop :=
  ∃ C : ℕ, ∀ z : ℕ, 0 < z →
    ∃ Γ : Finset Presentation, (∀ p ∈ Γ, SmallPresentation p (inverseBound C z)) ∧
    (∀ p ∈ Γ, Ψ p (inverseBound C z)) ∧
    ∀ N : ℕ, inverseBound C z ≤ N → ∀ g : ℤ → ℝ, (∀ n, |g n| ≤ 1) →
      (z : ℝ)⁻¹ ≤ boxUniformity (intSegment N) s g →
      ∃ p ∈ Γ, ∃ F, p.chart.Observable p.L F ∧
      ∃ x : ℤ → Space p.dim, Trajectory p.degree x ∧
        (inverseBound C z : ℝ)⁻¹ ≤ ‖𝔼 n ∈ intSegment N, (g n:ℂ) * conj (F (x n))‖

def QuantitativeInverseWhere (Ψ : Presentation → ℕ → Prop) : Prop :=
  ∀ s : ℕ, 2 ≤ s → QuantitativeInverseAt Ψ s

abbrev QuantitativeInverse : Prop := QuantitativeInverseWhere (fun _ _ => True)

theorem QuantitativeInverseWhere.forget {Ψ : Presentation → ℕ → Prop}
    (h : QuantitativeInverseWhere Ψ) : QuantitativeInverse := by
  intro s hs
  obtain ⟨C,hC⟩ := h s hs
  refine ⟨C,?_⟩
  intro z hz
  obtain ⟨Γ,hΓ,_,hd⟩ := hC z hz
  exact ⟨Γ,hΓ,fun _ _ => trivial,hd⟩

theorem QuantitativeInverse.cofinal (h : QuantitativeInverse) : CofinalInverse := by
  intro s
  refine ⟨max s 2,le_max_left _ _,?_⟩
  intro η hη
  obtain ⟨z,hz⟩ := exists_nat_one_div_lt hη
  obtain ⟨C,hC⟩ := h _ (le_max_right s 2)
  obtain ⟨Γ,_,_,hΓ⟩ := hC (z+1) (Nat.succ_pos z)
  have hp := inverseBound_pos C (z+1)
  refine ⟨Γ,_,by exact inv_pos.mpr (Nat.cast_pos.mpr hp),?_⟩
  filter_upwards [eventually_ge_atTop (inverseBound C (z+1))] with N hN
  intro g hg hu
  apply hΓ N hN g hg
  rw [Nat.cast_add,Nat.cast_one,← one_div]
  exact hz.le.trans hu

/-- Keep the chart information of each selected observable. This
allows one common bound on the whole finite list, independently of
the number of trajectories and the number of sites. -/
theorem freeze_small {Γ : Finset Presentation} {u : ℕ} {ε : ℝ}
    (hp : ∀ p ∈ Γ, SmallPresentation p u) (hε : 0 < ε) :
    ∃ T : Finset Letter, (∀ b ∈ T, SmallLetter b u) ∧
    (∀ b ∈ T, b.data ∈ Γ) ∧ ∀ p ∈ Γ, ∀ F, p.chart.Observable p.L F →
      ∀ x : ℤ → Space p.dim, Trajectory p.degree x →
      ∃ w ∈ signals T, ∀ n, ‖conj (F (x n)) - w n‖ ≤ ε := by
  choose E hE h using fun p : Presentation =>
    p.chart.finite_observables p.nonneg hε
  let b (p : Presentation) (i : ↥(E p)) : Letter := ⟨p,i.val,hE p _ i.property⟩
  refine ⟨Γ.biUnion (fun p => Finset.univ.image (b p)),?_,?_,?_⟩
  · intro a ha
    obtain ⟨p,hp',ha'⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha'
    exact SmallPresentation.letter (hp p hp')
  · intro a ha
    obtain ⟨p,hp',ha'⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha'
    exact hp'
  intro p hp' F hF x hx
  obtain ⟨G,hG,hg⟩ := h p _ hF.conjugate
  let i : ↥(E p) := ⟨G,hG⟩
  refine ⟨G ∘ x,Set.mem_iUnion₂.mpr ⟨b p i,Finset.mem_biUnion.mpr
    ⟨p,hp',Finset.mem_image_of_mem (b p) (Finset.mem_univ i)⟩,?_⟩,fun n => hg (x n)⟩
  exact ⟨x,hx,rfl⟩

def IntervalProbe (s z u : ℕ) (T : Finset Letter) : Prop :=
  ∀ N : ℕ, u ≤ N → ∀ g : ℤ → ℝ, (∀ n, |g n| ≤ 1) →
    (z : ℝ)⁻¹ ≤ boxUniformity (intSegment N) s g →
    ∃ w ∈ signals T, (u : ℝ)⁻¹ / 2 ≤ ‖𝔼 n ∈ intSegment N, (g n:ℂ) * w n‖

theorem QuantitativeInverseAt.finite {Ψ : Presentation → ℕ → Prop}
    {s : ℕ} (h : QuantitativeInverseAt Ψ s) :
    ∃ C : ℕ, ∀ z : ℕ, 0 < z → ∃ T : Finset Letter,
      (∀ b ∈ T, SmallLetter b (inverseBound C z)) ∧
      (∀ b ∈ T, Ψ b.data (inverseBound C z)) ∧ IntervalProbe s z (inverseBound C z) T := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro z hz
  obtain ⟨Γ,hΓ,hΨ,hd⟩ := hC z hz
  have hp := inverseBound_pos C z
  obtain ⟨T,hT,hp',hf⟩ := freeze_small hΓ
    (by positivity : 0 < (inverseBound C z : ℝ)⁻¹ / 2)
  refine ⟨T,hT,fun b hb => hΨ b.data (hp' b hb),?_⟩
  intro N hN g hg hu
  obtain ⟨p,hp',F,hF,x,hx,hlarge⟩ := hd N hN g hg hu
  obtain ⟨w,hw,hclose⟩ := hf p hp' F hF x hx
  have herr := correlation_error (u := fun n => conj (F (x n))) (hp.trans_le hN) hg hclose
  have htri := norm_sub_norm_le
    (𝔼 n ∈ intSegment N, (g n:ℂ)*conj (F (x n)))
    (𝔼 n ∈ intSegment N, (g n:ℂ)*w n)
  exact ⟨w,hw,by linarith only [htri,herr,hlarge]⟩

theorem QuantitativeInverseWhere.finite {Ψ : Presentation → ℕ → Prop}
    (h : QuantitativeInverseWhere Ψ) {s : ℕ} (hs : 2 ≤ s) :
    ∃ C : ℕ, ∀ z : ℕ, 0 < z → ∃ T : Finset Letter,
      (∀ b ∈ T, SmallLetter b (inverseBound C z)) ∧
      (∀ b ∈ T, Ψ b.data (inverseBound C z)) ∧ IntervalProbe s z (inverseBound C z) T :=
  (h s hs).finite

theorem QuantitativeInverse.finite (h : QuantitativeInverse) {s : ℕ} (hs : 2 ≤ s) :
    ∃ C : ℕ, ∀ z : ℕ, 0 < z → ∃ T : Finset Letter,
      (∀ b ∈ T, SmallLetter b (inverseBound C z)) ∧ IntervalProbe s z (inverseBound C z) T := by
  obtain ⟨C,hC⟩ := QuantitativeInverseWhere.finite h hs
  refine ⟨C,?_⟩
  intro z hz
  obtain ⟨T,hT,_,hI⟩ := hC z hz
  exact ⟨T,hT,hI⟩

end SarnakK.Malcev
