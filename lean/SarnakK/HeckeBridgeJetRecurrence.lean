module

public import SarnakK.HeckeBridgeJetSizes
public import SarnakK.TowerRanges

/-!
# Passing scalar recurrence on prime labels to one entire homogeneous component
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

/-- The scalar recurrence problem for homogeneous forms. Smallness
of the global remainder is tested on a fixed determining grid. -/
def Recurs (e : Coordinates K) (s : ℕ) (P : Finset (𝓞 K))
    (ρ : ℝ) (T N h W q Y : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ s → ∀ f : 𝓞 K → ℝ, Form e j f →
  ∀ E : Finset (↥P), (T:ℝ)⁻¹ < ρ * E.card →
    (∀ d ∈ E, ∃ y, Denom q y ∧ (h:ℝ)^j * |f d.val - y| ≤ W) →
    ∃ g, Form e j g ∧ (∀ t, Denom Y.factorial (g t)) ∧
      ∀ t, Samples e s t → (N:ℝ)^j * |f t - g t| ≤ Y

def ScalarRecurrence (A : BallSupply K) (e : Coordinates K) (s : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ t Y : ℕ → ℕ, TowerBound t ∧ TowerBound Y ∧
      ∀ n i, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} {ξ c : ℝ} {h : ℕ},
        A.Cell i ξ c P → SideRange i h →
        ∀ T W q : ℕ, 0 < T → T ≤ u n → W ≤ u n → 0 < q → q ≤ u n →
          Recurs e s P (ratio K i) T (2^i*h) h W q (Y n)

namespace Jet
variable {J : Jet e s A} {x : A} {M : ∀ d : ↥P, PrimeAlphabet P d → A →+ A}
    {E : Finset (↥P)}

def Hits (J : Jet e s A) (M : ∀ d : ↥P, PrimeAlphabet P d → A →+ A)
    (h W q : ℕ) (x : A) (E : Finset (↥P)) : Prop :=
  ∀ d ∈ E, ∃ r a z, J.Small h W a ∧ J.Rational q z ∧ M d r x = a + z

theorem peel (ha : J.Action P N h C M) (hr : Recurs e s P ρ T N h W q Y)
    (hh : (T:ℝ)⁻¹ < ρ * E.card) (hx : J.Supports (j+1) x) (hj : j+1 ≤ s)
    (he : J.Hits M h W q x E) :
    ∃ a z, J.Small N Y a ∧ J.Rational Y.factorial z ∧ J.Supports j (x - (a+z)) := by
  have hit (b : J.I (j+1)) (d) (hd : d ∈ E) :
      ∃ y, Denom q y ∧ (h:ℝ)^(j+1) * |J.coeff (j+1) b x d.val - y| ≤ W := by
    obtain ⟨r,a,z,hs,hq,hx'⟩ := he d hd
    refine ⟨_,hq _ b 1,?_⟩
    have H := ha.leading d r _ _ hx b 1
    rw [mul_one,hx',map_add,Pi.add_apply] at H
    rw [← H,add_sub_cancel_right]
    exact hs _ b _ (Or.inl rfl)
  choose g hg hg' h using fun b => hr (j+1) (Nat.succ_pos _) hj _ (J.form _ b x) E hh (hit b)
  obtain ⟨z,hz,hz'⟩ := J.lift _ hj g hg
  obtain ⟨y,hy,hy'⟩ := J.lift _ hj (fun b => J.coeff _ b x) (fun b => J.form _ _ x)
  refine ⟨y-z,z,?_,?_,?_⟩
  · intro k b t ht
    rw [map_sub,Pi.sub_apply]
    by_cases hk : j+1 = k
    · subst k
      rw [hy,hz]
      exact h b t ht
    simp [hy' _ hk,hz' _ hk]
  · intro k b t
    by_cases hk : j+1 = k
    · subst k
      rw [hz]
      exact hg' _ _
    exact ⟨0,by simp [hz' _ hk]⟩
  rw [sub_add_cancel]
  apply (hx.sub (show J.Supports (j+1) y from fun k hk => hy' _ hk.ne)).pred
  intro b
  rw [map_sub,hy,sub_self]

end Jet
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
