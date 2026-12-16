module

public import SarnakK.MarkWaveFaces
public import SarnakK.MarkWaveThreshold

/-!
# Upper tables for observables with moving discontinuities

Take the maximum on each nonempty cell of the common partition. On
cells avoiding all cut faces this costs only the prescribed modulus
of continuity. On the remaining cells the cost is at most two.
The partition itself is independent of the choice of faces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

variable {V L : Type} [Fintype V] {π : V → L} {f : V → ℝ} {η t : ℝ}

theorem upper_table (π : V → L) (hf : ∀ x, |f x| ≤ 1) :
    ∃ a : L → ℝ, (∀ l, |a l| ≤ 1) ∧ (∀ v, f v ≤ a (π v)) ∧
      ∀ v, ∃ w, π v = π w ∧ a (π v) = f w := by
  have h (l : L) : ∃ b : ℝ, |b| ≤ 1 ∧ (∀ v, π v = l → f v ≤ b) ∧
      ∀ v, π v = l → ∃ w, π w = l ∧ b = f w := by
    let S := Finset.univ.filter (fun v => π v = l)
    by_cases he : S.Nonempty
    · obtain ⟨w,hw,hm⟩ := Finset.exists_max_image S f he
      exact ⟨f w,hf w,fun v hv => hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v,hv⟩),
        fun _ _ => ⟨w,(Finset.mem_filter.mp hw).2,rfl⟩⟩
    have hn (v : V) (hv : π v = l) : False :=
      he ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
    exact ⟨0,by simp,fun v hv => (hn v hv).elim,fun v hv => (hn v hv).elim⟩
  choose a ha hm hr using h
  refine ⟨a,ha,fun v => hm _ v rfl,fun v => ?_⟩
  obtain ⟨w,hw,he⟩ := hr _ v rfl
  exact ⟨w,hw.symm,he⟩

theorem majorize_outside (hf : ∀ x, |f x| ≤ 1) (hη : 0 ≤ η) (S : Finset V)
    (h : ∀ x, x ∉ S → ∀ y, π x = π y → |f x - f y| ≤ η)
    (hs : η * Fintype.card V + 2 * S.card ≤ t * Fintype.card V) :
    Majorized π f 1 t := by
  obtain ⟨a,ha,hm,hr⟩ := upper_table π hf
  refine ⟨a,ha,hm,?_⟩
  have he (x : V) : a (π x) ≤ f x + η + (if x ∈ S then 2 else 0) := by
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      linarith only [hη,(abs_le.mp (ha (π x))).2,(abs_le.mp (hf x)).1]
    obtain ⟨y,hy,ha'⟩ := hr x
    rw [ite_eq_right hx,add_zero,ha']
    linarith only [(abs_le.mp (h x hx y hy)).1]
  refine (Finset.sum_le_sum (fun x _ => he x)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_mem,
    Finset.univ_inter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_const,nsmul_eq_mul]
  linarith only [hs]

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
variable {N H k : ℕ} {σ : ↥(cube e N) → L} {g : ↥(cube e N) → ℝ}

def OnCells (π : ↥(cube e N) → L) (k : ℕ) (g : ↥(cube e N) → ℝ) (η : ℝ) : Prop :=
  (∀ x, |g x| ≤ 1) ∧ ∃ u : Fin k → LinearCut K, ∀ x y, π x = π y →
    (∀ i, cutAt (u i) x.val ↔ cutAt (u i) y.val) → |g x - g y| ≤ η

theorem OnCells.refine {L' : Type} {σ' : ↥(cube e N) → L'} (h : OnCells σ k g η)
    (he : ∀ x y, σ' x = σ' y → σ x = σ y) : OnCells σ' k g η := by
  obtain ⟨hu,u,hh⟩ := h
  exact ⟨hu,u,fun x y hxy => hh x y (he x y hxy)⟩

theorem OnCells.majorize (h : OnCells σ k g (t/8)) (ht : 0 < t)
    (hf : Fine e H σ) (hH : 0 < H) (hN : H ≤ N)
    (hh : 8 * k * (3:ℝ)^dK ≤ t * H) : Majorized σ g 1 (t/2) := by
  obtain ⟨hu,u,hh'⟩ := h
  refine majorize_outside hu (by positivity : 0 ≤ t/8) (mixed σ u)
    (fun x hx y hxy => hh' x y hxy (outside_mixed hx hxy)) ?_
  have hs := hf.mixed_card hH hN u
  have hs' : ((mixed σ u).card:ℝ)*H ≤ k * ((3:ℝ)^dK * Fintype.card ↥(cube e N)) :=
    by exact_mod_cast hs
  have he := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (Fintype.card ↥(cube e N)))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hH : (0:ℝ) < H)
  linarith only [hs',he,show 0 ≤ t * H * Fintype.card ↥(cube e N) by positivity]

end SarnakK.PrimeTransfer.MarkWave
