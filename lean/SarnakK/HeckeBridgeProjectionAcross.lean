module

public import SarnakK.HeckeBridgeProjectionStep

/-!
# Tower bounds for all intermediate transport tables in a filtered projection
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport
variable {r q W C Z N V : ℕ} {x y : 𝓞 K → B}

def Price (p : ℕ → ℕ → ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → TowerBound (fun n => p n (u n))

variable {A : BallSupply K} {p : ℕ → ℕ → ℕ}

def Across (A : BallSupply K) (e : Coordinates K) (s j : ℕ) (p : ℕ → ℕ → ℕ) : Prop :=
  ∀ u C T : ℕ → ℕ, TowerBound u → TowerBound C → TowerBound T → (∀ n, 0 < T n) →
    ∃ t Y : ℕ → ℕ, TowerBound t ∧ TowerBound Y ∧
      ∀ n i, t n ≤ i →
      ∀ {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ c : ℝ} {h : ℕ},
        A.Cell i ξ c P → SideRange i h →
      ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G],
      ∀ {S : Bundle K G B} {d k : ℕ} {F : Flag e S d k s},
        F.Arithmetic → S.Projected S.base → k ≤ u n →
      ∀ {U : ℕ → Subgroup (𝓞 K → B)} {H : Subgroup (𝓞 K → B)},
        Plan F P i h (C n) (p n) U H j →
        Nonempty (Stage F P i h (u n) (Y n) (U j) H ((j:ℝ)*(T n:ℝ)⁻¹))

theorem across_zero (A : BallSupply K) (e : Coordinates K) (s : ℕ) (p : ℕ → ℕ → ℕ) :
    Across A e s 0 p := by
  intro u C T hu _ _ _
  refine ⟨fun _ => 0,fun n => 1+u n,TowerBound.const 0,(TowerBound.const 1).add hu,?_⟩
  intro n i hi P _ ξ c h _ _ G B _ _ _ S d k F ha hx hk U H a
  rw [a.start,Nat.cast_zero,zero_mul]
  obtain ⟨hs,hr⟩ := pack_one ha (2^i*h) (1+u n)
  let t := Table.start (s := F.pack h (u n)) (H := H)
    (ρ := ratio K i) (L := restrict e (2^i*h) P) (show S.base ∈ S.image from hx) hs hr
  refine ⟨t.relax (Nat.le_add_right _ _) le_rfl (fun _ _ h => h) ?_ (fun _ h => h)⟩
  intro x p hp
  exact Admits.relax hp (fun _ _ h => pack_smooth h (Nat.le_add_left _ _))
    (fun _ _ h => pack_increase h (Nat.le_add_left _ _))


theorem across_step {j : ℕ} (hr : ScalarRecurrence A e s) (hp : Price p)
    (h : Across A e s j p) : Across A e s (j+1) p := by
  intro u C T hu hC hT hT'
  obtain ⟨t,W,ht,hW,hw⟩ := h u C T hu hC hT hT'
  obtain ⟨R,hR⟩ := expansion e
  let T' (n) := (1+W n)*T n
  let D (n) := C n + p n (W n) + (p n (W n)).factorial + T' n
  have hT'' (n) : 0 < T' n := Nat.mul_pos (by omega) (hT' n)
  have hD : TowerBound D :=
    ((hC.add (hp W hW)).add (factorial_size (hp W hW))).add
      (((TowerBound.const 1).add hW).mul hT)
  have hd (n) : 0 < D n := (hT'' n).trans_le (Nat.le_add_left _ _)
  obtain ⟨t',Y,ht',hY,hy⟩ := Jet.split hr hD hd
  obtain ⟨Z,hZ,hz⟩ := triple_tower hu
    (fun n k _ _ => correctedSize dK k s R (W n) (p n (Y n)))
    (fun _ _ _ hk _ _ => correctedSize_tower dK hk (TowerBound.const s)
      (TowerBound.const R) hW (hp Y hY))
  let t'' (n) := t n + t' n + s
  let Z' (n) := Z n + W n*Y n
  refine ⟨t'',Z',(ht.add ht').add (TowerBound.const s),hZ.add (hW.mul hY),?_⟩
  intro n i hi P _ ξ c l hc hl G B _ _ _ S d k F ha hx hk U H a
  unfold t'' at hi
  obtain ⟨m⟩ := hw n i (by omega) hc hl ha hx hk (a.take (Nat.le_succ _))
  obtain ⟨b⟩ := a.layer j (Nat.lt_succ_self _)
  have h₀ : (i+1)^7 ≤ l := hl.2.elim (fun z => z.1)
    (fun z => (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i)).trans z)
  have h₁ := Nat.le_self_pow (by decide : 7 ≠ 0) (i+1)
  have hcd : C n ≤ D n := by unfold D; omega
  have he := hy n i (by omega) hc hl (T' n) (p n (W n)) (p n (W n)).factorial
    b.R (hT'' n) (Nat.le_add_left _ _) (by unfold D; omega)
    (Nat.factorial_pos _) (by unfold D; omega) b.pos (b.bound.trans hcd)
    b.jet (b.card.trans hcd) b.action
  let m' := b.step (a.inside _ (Nat.lt_succ_self _)) ha (hR hc) (by omega)
    ((hz n k k k hk hk hk).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _) m he
  have hc' : (j:ℝ)*(T n:ℝ)⁻¹ + W n*(T' n:ℝ)⁻¹ ≤ (↑(j+1):ℝ)*(T n:ℝ)⁻¹ := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add le_rfl (exceptional_cost (hT' n) (hT'' n)
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  exact ⟨m'.relax le_rfl hc' (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)⟩

theorem across (hr : ScalarRecurrence A e s) (hp : Price p) (j : ℕ) :
    Across A e s j p := by
  induction j with
  | zero => exact across_zero _ _ _ _
  | succ j h => exact across_step hr hp h

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
