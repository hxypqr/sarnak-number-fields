module

public import SarnakK.MarkWaveEnvelope
public import SarnakK.HeckeBridgeLiftComparison

/-!
# Comparison of lifts with a unique trajectory

Only a finite label on the fixed global trajectory is required.
The discontinuity arrangement and the observable can be chosen
after discarding the exceptional rows.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Filter
open scoped Classical BigOperators

variable {D V L : Type} [Fintype V] {R : D → Type} {q : ∀ d, V → R d}
    {π : V → L} {f : V → ℝ} {b ε : ℝ} {d : D} {r : R d}

theorem Accurate.mean [Nonempty V] [Nonempty (Slice q d r)]
    (h : Accurate π q d r ε) (he : 0 ≤ ε) (hf : Majorized π f 1 b) :
    (𝔼 x : Slice q d r, f x.val) ≤ (𝔼 v, f v) + (b + ε) := by
  obtain ⟨a,ha,hm,hb⟩ := hf
  have hu : Majorized π (fun v => a (π v)) 1 (ε/2) :=
    ⟨a,ha,fun _ => le_rfl,le_add_of_nonneg_right (by positivity)⟩
  have hs : 0 < (Fintype.card (Slice q d r):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hv : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,div_le_iff₀ hs]
  refine (Finset.sum_le_sum (fun x _ => hm x.val)).trans ((h _ hu).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (fraction_nonneg q d r)) le_rfl).trans_eq ?_
  unfold fraction size
  field_simp
  ring

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
variable {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)]
    {N i H u k : ℕ} {X : Type} {t : ℝ}

set_option maxHeartbeats 900000 in
theorem GoodPartition.zero [Fintype L] (h : GoodPartition e i u P N)
    (hn : 0 < N) (hr : ∀ d r, Nonempty (Slice (cubeClasses e P N) d r))
    (hH : 0 < H) (hN : H ≤ N) (ht : 0 < t)
    (hh : 8 * k * (3:ℝ)^dK ≤ t * H)
    (hu : (u:ℝ)⁻¹ ≤ t/2) (hL : Fintype.card L * (2*dK*H)^dK ≤ u)
    {tests : Set (↥(cube e N) → X → ℝ)} {orbit : Set (↥(cube e N) → X)}
    {rows : ∀ d r, Set (Slice (cubeClasses e P N) d r → X)}
    {x : ↥(cube e N) → X} (hx : x ∈ orbit) (π₀ : ↥(cube e N) → L)
    (hl : ∀ d r, ∀ y ∈ rows d r, ∀ v, y v = x v.val)
    (hf : ∀ F ∈ tests, OnCells π₀ k (fun v => F v (x v)) (t/8)) :
    LiftComparison (cubeClasses e P N) tests orbit rows (ratio K i) t := by
  have : Nonempty ↥(cube e N) := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe,card_cube]; positivity)
  obtain ⟨π,hπ⟩ := mesh e hn hH
  let J := L × (Fin dK → Fin (2*dK*H))
  let σ := fun v => (π₀ v,π v)
  have hJ : Fintype.card J ≤ u := by
    simpa only [J,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using hL
  obtain ⟨E,hE,he⟩ := h J hJ σ
  refine ⟨E,hE.trans (by linarith only [hu,ht]),?_⟩
  intro d r hgood F hF y hy
  have : Nonempty (Slice (cubeClasses e P N) d r) := hr d r
  have hF' : OnCells σ k (fun v => F v (x v)) (t/8) :=
    (hf F hF).refine (fun _ _ h => congrArg Prod.fst h)
  have hmesh : Fine e H σ := hπ.refine (fun _ _ h => congrArg Prod.snd h)
  have hm := (he d r hgood).mean (inv_nonneg.mpr (Nat.cast_nonneg _))
    (hF'.majorize ht hmesh hH hN hh)
  refine ⟨x,hx,?_⟩
  simp only [hl d r y hy]
  exact hm.trans (add_le_add le_rfl (by linarith only [hu]))

end SarnakK.PrimeTransfer.MarkWave
