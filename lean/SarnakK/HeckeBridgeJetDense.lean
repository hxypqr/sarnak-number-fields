module

public import SarnakK.HeckeBridgeJetStep
public import SarnakK.HeckeBridgeLiftCosts

/-!
# Uniform bounds for repeated removal of positive homogeneous terms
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

def Dense (B : BallSupply K) (e : Coordinates K) (s j : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ t Y : ℕ → ℕ, TowerBound t ∧ TowerBound Y ∧
      ∀ n i, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} {ξ c : ℝ} {h : ℕ},
        B.Cell i ξ c P → SideRange i h →
        ∀ T W q C : ℕ, 0 < T → T ≤ u n → W ≤ u n → 0 < q → q ≤ u n → 0 < C → C ≤ u n →
        ∀ {A : Type} [AddCommGroup A] (J : Jet e s A),
        Fintype.card (J.I 0) ≤ u n →
        ∀ {M : ∀ d : ↥P, PrimeAlphabet P d → A →+ A}, J.Action P (2^i*h) h C M →
        ∀ E : Finset (↥P), (T:ℝ)⁻¹ < ratio K i * E.card →
        ∀ x, J.Supports j x → J.Hits M h W q x E → Nonempty (J.Matches M x (2^i*h) h W q (Y n))

variable {B : BallSupply K}

theorem dense_zero (B : BallSupply K) (e : Coordinates K) (s : ℕ) : Dense B e s 0 := by
  intro u hu _
  let Y (n) := u n + (2*(u n*u n)+1)^(u n)
  let t (n) := u n*u n
  refine ⟨t,Y,hu.mul hu,hu.add (variable_power
    (((TowerBound.const 2).mul (hu.mul hu)).add (TowerBound.const 1)) hu),?_⟩
  intro n i hi P ξ c h _ hh T W q C _ _ hw hq hq' _ _ A _ J hJ M ha E _ x hx _
  have h₀ : (i+1)^7 ≤ h := hh.2.elim (fun z => z.1)
    (fun z => (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i)).trans z)
  have h₁ : q*W < h := ((Nat.mul_le_mul hq' hw).trans hi).trans_lt
    ((Nat.le_self_pow (by decide : 7 ≠ 0) (i+1)).trans h₀)
  refine fixed_list ha hx hq h₁ (hq'.trans (Nat.le_add_right _ _))
    (hw.trans (Nat.le_add_right _ _)) ?_
  exact ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul hq' hw)) 1) _).trans
    (Nat.pow_le_pow_right (by positivity) hJ)).trans (Nat.le_add_left _ _)

theorem dense_step (hr : ScalarRecurrence B e s) (hj : j+1 ≤ s) (h : Dense B e s j) :
    Dense B e s (j+1) := by
  intro u hu hu'
  obtain ⟨t,Y,ht,hY,hy⟩ := hr u hu hu'
  have fact {f : ℕ → ℕ} (hf : TowerBound f) : TowerBound (fun n => (f n).factorial) :=
    (variable_power hf hf).mono (fun _ => Nat.factorial_le_pow _)
  let U (n) := u n + u n*Y n + u n*(u n*(Y n).factorial)
  have hU : TowerBound U := (hu.add (hu.mul hY)).add (hu.mul (hu.mul (fact hY)))
  have huu (n) : u n ≤ U n := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨t',V,ht',hV,hv⟩ := h U hU (fun n => (hu' n).trans_le (huu n))
  let D (n) := Y n + V n + (Y n).factorial*(V n).factorial
  refine ⟨fun n => t n + t' n,D,ht.add ht',(hY.add hV).add ((fact hY).mul (fact hV)),?_⟩
  intro n i hi P ξ c H hc hh T W q C hT hT' hw hq hq' hC hC' A _ J hJ M ha E hE x hx he
  change t n + t' n ≤ i at hi
  have hrec := hy n i (by omega) hc hh T W q hT hT' hw hq hq'
  obtain ⟨a,z,hs,hz,hd⟩ := peel ha hrec hE hx hj he
  have hw' : W + C*Y n ≤ U n :=
    (Nat.add_le_add hw (Nat.mul_le_mul_right _ hC')).trans (Nat.le_add_right _ _)
  have hq'' : q*(C*(Y n).factorial) ≤ U n :=
    (Nat.mul_le_mul hq' (Nat.mul_le_mul_right _ hC')).trans (Nat.le_add_left _ _)
  obtain ⟨m⟩ := hv n i (by omega) hc hh T _ _ C hT (hT'.trans (huu n))
    hw' (Nat.mul_pos hq (Nat.mul_pos hC (Nat.factorial_pos _))) hq'' hC (hC'.trans (huu n))
    J (hJ.trans (huu n)) ha E hE _ hd (he.remove ha hs hz)
  exact ⟨m.restore ha hs hz (Nat.le_add_right _ _) (Nat.le_add_left _ _)⟩

theorem dense_of_recurrence (hr : ScalarRecurrence B e s) {j : ℕ} (hj : j ≤ s) :
    Dense B e s j := by
  induction j with
  | zero => exact dense_zero B e s
  | succ j ih => exact dense_step hr hj (ih (by omega))

end Jet
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
