module

public import SarnakK.WalkWindow
public import SarnakK.EdgeJointScreen

/-!
# A common terminal estimate for all sufficiently dense subgraphs of the overlap graph
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open Filter NumberField PrimeTransfer Hecke ColourMatrix OrbitOrders
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open ArchPeriod MarkGraph

def TerminalReady {I P : Finset (𝓞 K)} (F : Arcs I P)
    (M Y Q X : ℝ) (D B m d l : ℕ) : Prop :=
  ∀ {G : Arcs I P} {S : Finset (𝓞 K)} {t E : ℝ} {n : ℕ},
    G ⊆ F → Network G S t → 1 ≤ t*(D:ℝ)^l →
    0 ≤ E → E ≤ X^m → (Real.log X)^2 ≤ (n:ℝ) →
      TerminalData G S t (8*M/Y/t) Q (X^terminalPower K m B d)
        E d (D^(1+(l+1)*2)) n

theorem graph_pack {Z P : Finset (𝓞 K)} {F : Arcs Z P}
    {f : ↥Z → 𝓞 K → ℂ} {H Q N : ℕ} {L X R C θ : ℝ}
    (h : Rich Z P F f H Q N L X R C θ) (hH : 0 < H) (hX : 1 ≤ X)
    (hc : C ≤ X) {m : ℕ} (hm : dK+1 ≤ m) :
    (Z.card:ℝ) ≤ C*(X/H)^dK ∧ (Z.card:ℝ) ≤ X^m := by
  have hp : (Z.card:ℝ) ≤ C*(X/H)^dK := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact h.pack
  refine ⟨hp,hp.trans ?_⟩
  calc
    _ ≤ X*X^dK := mul_le_mul hc (pow_le_pow_left₀ (by positivity)
      (div_le_self (by positivity) (by exact_mod_cast hH : 1 ≤ (H:ℝ))) _) (by positivity)
        (by positivity)
    _ = X^(dK+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hX hm

set_option maxHeartbeats 1800000 in
theorem walk_graph (A : BallSupply K) (a b B J : ℕ) (hb : 32 ≤ b)
    {α γ M : ℝ} (ha : 0 < α) (hg : 0 < γ) (hM : 0 < M)
    (C : ℝ) (m d l : ℕ) (hm : dK+1 ≤ m) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D : ℕ}, MarkedWindow a b B J i u H X →
      i+1 ≤ D → D^(1+(l+1)*2+1) ≤ 2^i →
      ∀ {Z : Finset (𝓞 K)} {F : Arcs Z (A.T (2^u))} {f : ↥Z → 𝓞 K → ℂ}
        {H' N : ℕ} {L R θ : ℝ},
        0 < H' → Rich Z (A.T (2^u)) F f H' (2^u) N L X R C θ →
        Joint F (α*(X/H')^dK) M (γ*(X/H')^dK)
          (2*primeError (2^u)) (X^terminalPower K m B d) →
        TerminalReady F M (α*(X/H')^dK) (2^u:ℕ) X D B m d l := by
  have hv := window_late a b B J (by omega : 1 < b)
    ((eventually_ge_atTop (2:ℕ)).and ((eventually_ge_atTop (orbitLoss d)).and
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (8*M*C/α)))))
    (Eventually.of_forall (fun _ : ℕ => True.intro))
  filter_upwards [walk_window A a b B J hb ha hg hM m d l,hv,eventually_ge_atTop 1,
    eventually_ge_atTop C] with X hw hl hX hC
  intro i u H D w hd hpow Z F f H' N L R θ hh hf hj G S t E n hG hS ht hE hE' hn
  obtain ⟨h₂,h₁,h₃⟩ := (hl w).1
  have hi : i ≤ D := by omega
  obtain ⟨hp,hZ⟩ := graph_pack hf hh hX hC hm
  exact hw w (h₂.trans hi) (h₁.trans hi) hpow (by positivity)
    (h₃.trans (Nat.cast_le.mpr hi)) hp ((Nat.cast_le.mpr (Finset.card_le_card hS.subset)).trans hZ)
    hG hS ht hj hE hE' hn

end SarnakK.SimLift
