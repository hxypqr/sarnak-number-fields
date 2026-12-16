module

public import SarnakK.SignBridgeGraphRich
public import SarnakK.PrimeFibre

/-!
# Keeping a dense graph over distinct rational primes
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {i u k H N J D : ℕ}
    {A : BallSupply K} {B L X θ C M δ β c : ℝ} {P : Finset (𝓞 K)}
variable {Z R : Finset (𝓞 K)} {Q : ℕ} {F : ↥Z → 𝓞 K → ℂ}
    {E E' : Finset ((↥Z × ↥R) × (↥Z × ↥R))}

theorem Rich.restrict (h : Rich Z R E F H Q N L X B C θ)
    (hsub : E' ⊆ E) (hs : ∀ e ∈ E', e.swap ∈ E')
    (ht : δ ≤ θ) (hd : δ * X^dK * (R.card:ℝ)^2 < E'.card * (H:ℝ)^dK) :
    Rich Z R E' F H Q N L X B C δ := by
  refine ⟨h.centre,h.apart,h.pack,hd,hsub.trans h.activeEdges,h.unique,hs,
    fun a ha => h.distinct a (hsub ha),fun a ha => h.near a (hsub ha),?_⟩
  exact fun a ha => (mul_le_mul_of_nonneg_right ht (by positivity)).trans
    (h.overlap a (hsub ha))

theorem Rich.volume (h : Rich Z R E F H Q N L X B C θ)
    (ht : 0 ≤ θ) (hC : 0 < C) :
    θ * Z.card * (R.card:ℝ)^2 < C * E.card := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (H:ℝ)^dK by positivity)
  calc
    _ = θ * (Z.card*(H:ℝ)^dK) * (R.card:ℝ)^2 := by ring
    _ ≤ θ * (C*X^dK) * (R.card:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.pack ht) (sq_nonneg _)
    _ = C * (θ * X^dK * (R.card:ℝ)^2) := by ring
    _ < _ := (mul_lt_mul_of_pos_left h.dense hC).trans_eq (by ring)

/-- An error with at most one free label per centre can be paid for
by a small fraction of the graph. -/
theorem Rich.afford (h : Rich Z R E F H Q N L X B C θ)
    (ht : 0 ≤ θ) (hC : 0 < C) {m : ℕ} (hm : C * m ≤ θ * R.card) :
    Z.card * R.card * m < E.card := by
  apply Nat.cast_lt (α := ℝ) |>.mp
  apply lt_of_mul_lt_mul_left _ hC.le
  rw [Nat.cast_mul,Nat.cast_mul]
  calc
    _ = Z.card * (R.card:ℝ) * (C*m) := by ring
    _ ≤ Z.card * (R.card:ℝ) * (θ*R.card) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = θ * Z.card * (R.card:ℝ)^2 := by ring
    _ < _ := h.volume ht hC

def disjointPrimes (E : Finset ((↥Z × ↥R) × (↥Z × ↥R))) :=
  E.filter fun e => rationalBelow e.1.2.val ≠ rationalBelow e.2.2.val

theorem Rich.disjoint (h : Rich Z R E F H Q N L X B C θ)
    (hp : ∀ p ∈ R, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑R)
    (ht : 0 ≤ θ) (hC : 0 < C) (hm : C * ((2*dK:ℕ):ℝ) ≤ θ * R.card) :
    Rich Z R (disjointPrimes E) F H Q N L X B C (θ/2) := by
  have hcost := h.afford ht hC hm
  have hb := fibre_count h.unique (P := R) (fun a => a.2.property) rationalBelow
    (fun q hq => rational_fibre_bound R hp hi hq)
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hb
  let t (e : (↥Z × ↥R) × (↥Z × ↥R)) := rationalBelow e.1.2.val = rationalBelow e.2.2.val
  have hc : (E.filter t).card ≤ Z.card * R.card * dK :=
    (Finset.card_le_card (Finset.filter_subset_filter t h.activeEdges)).trans hb
  have hd : E.card ≤ 2 * (disjointPrimes E).card := by
    have he : (E.filter t).card + (disjointPrimes E).card = E.card :=
      Finset.card_filter_add_card_filter_not t
    rw [← mul_assoc,mul_right_comm] at hcost
    omega
  apply h.restrict (Finset.filter_subset _ _) _ (by linarith)
  · have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd)
      (show 0 ≤ (H:ℝ)^dK by positivity)
    rw [Nat.cast_mul,Nat.cast_ofNat] at he
    unfold disjointPrimes at he
    linarith only [h.dense,he]
  · intro a ha
    obtain ⟨ha,hne⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨h.symmetric _ ha,Ne.symm hne⟩

end SarnakK.PrimeTransfer.MarkGraph
