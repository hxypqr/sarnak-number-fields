module

public import SarnakK.HeckeBridgeJetDense

/-!
# Finite exact splittings on a prime cell with a common exceptional set
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
open Interpolation Malcev Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s i h j N W q T C B Y u : ℕ} {ρ : ℝ} {P : Finset (𝓞 K)}
    {A : Type} [AddCommGroup A]

namespace Jet
variable {J : Jet e s A} {x y a z : A} {r V k : ℕ}

variable [∀ d, Fintype (PrimeAlphabet P d)]
    {M : ∀ d : ↥P, PrimeAlphabet P d → A →+ A}

def Matches.splittings (m : J.Matches M x N h W q Y) (ρ : ℝ) (T : ℕ) :
    Splittings ρ M x (J.sizes h W q) (J.sizes N Y Y.factorial) Y (T:ℝ)⁻¹ where
  I := m.I
  card := m.card
  left i := x - m.right i
  right := m.right
  small := m.small
  rat := m.rat
  split i := (sub_add_cancel _ _).symm
  exceptional _ _ := False
  budget := by simp [density]
  cover d r _ a z hs hr he := by
    obtain ⟨i,hi⟩ := m.cover d r a z hs hr he
    exact ⟨i,by rw [map_sub,he,hi,add_sub_cancel_right],hi⟩

def exceptional (E : Finset (↥P)) (d : ↥P) (_ : PrimeAlphabet P d) := d ∈ E

omit [NumberField K] in
theorem exceptional_density (E : Finset (↥P)) (hρ : 0 ≤ ρ) :
    density ρ (exceptional E) ≤ ρ * E.card := by
  refine mul_le_mul_of_nonneg_left ?_ hρ
  have h : (E.card:ℝ) = ∑ d : ↥P, if d ∈ E then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter,show Finset.univ.filter (fun d => d ∈ E) = E by ext; simp]
    simp
  rw [h]
  apply Finset.sum_le_sum
  intro d _
  by_cases hd : d ∈ E
  · simp only [exceptional,hd,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_le_one
  simp [exceptional,hd]

theorem split_or_few (hρ : 0 ≤ ρ)
    (hdense : ∀ E : Finset (↥P), (T:ℝ)⁻¹ < ρ * E.card →
      J.Hits M h W q x E → Nonempty (J.Matches M x N h W q Y)) :
    Nonempty (Splittings ρ M x (J.sizes h W q) (J.sizes N Y Y.factorial) Y (T:ℝ)⁻¹) := by
  let E := Finset.univ.filter fun d => ∃ r a z, J.Small h W a ∧ J.Rational q z ∧ M d r x = a+z
  rcases lt_or_ge (T:ℝ)⁻¹ (ρ*E.card) with ht|ht
  · obtain ⟨m⟩ := hdense E ht (fun _ hd => (Finset.mem_filter.mp hd).2)
    exact ⟨m.splittings ρ T⟩
  refine ⟨⟨Empty,by simp,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,
    fun i => i.elim,exceptional E,(exceptional_density E hρ).trans ht,?_⟩⟩
  intro d r he a z hs hr hx
  exact (he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,a,z,hs,hr,hx⟩)).elim

variable {B : BallSupply K}

theorem split (hr : ScalarRecurrence B e s) {u : ℕ → ℕ} (hu : TowerBound u)
    (hu' : ∀ n, 0 < u n) :
    ∃ t Y : ℕ → ℕ, TowerBound t ∧ TowerBound Y ∧
      ∀ n i, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ c : ℝ} {h : ℕ},
        B.Cell i ξ c P → SideRange i h →
        ∀ T W q C : ℕ, 0 < T → T ≤ u n → W ≤ u n → 0 < q → q ≤ u n → 0 < C → C ≤ u n →
        ∀ {A : Type} [AddCommGroup A] (J : Jet e s A),
        Fintype.card (J.I 0) ≤ u n →
        ∀ {M : ∀ d : ↥P, PrimeAlphabet P d → A →+ A}, J.Action P (2^i*h) h C M →
        ∀ x, Nonempty (Splittings (ratio K i) M x (J.sizes h W q)
          (J.sizes (2^i*h) (Y n) (Y n).factorial) (Y n) (T:ℝ)⁻¹) := by
  obtain ⟨t,Y,ht,hY,hy⟩ := dense_of_recurrence hr le_rfl u hu hu'
  refine ⟨t,Y,ht,hY,?_⟩
  intro n i hi P _ ξ c h hc hh T W q C hT hT' hw hq hq' hC hC' A _ J hJ M ha x
  exact split_or_few (ratio_pos _).le fun E he =>
    hy n i hi hc hh T W q C hT hT' hw hq hq' hC hC' J hJ ha E he x (J.supports x)

end Jet
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
