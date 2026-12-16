module

public import SarnakK.RowSignBoundary
public import SarnakK.TimedBalance

/-!
# Moving the endpoints of a short archimedean displacement into a box

The two sites are lattice points. In the fixed integral basis, their
difference is written as the difference of two short positive vectors.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open MarkWave OrdinaryLaw Frequency
local notation "J" => Fin (Module.finrank ℚ K)

theorem displacement_cube (e : Coordinates K) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 ≤ r → ∀ x y : 𝓞 K, ‖arch K y - arch K x‖ ≤ r →
      (∀ j, |(e (y-x) j : ℝ)| ≤ A*r) ∧
      ∃ a ∈ cube e (⌊A*r⌋₊+1), ∃ b ∈ cube e (⌊A*r⌋₊+1), y-x = a-b := by
  obtain ⟨F,hF⟩ := arch_time_coordinates e
  let A := ‖F‖+1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  intro r hr x y h
  have ht : ‖rawTime e (y-x)‖ ≤ A*r := by
    rw [← hF]
    refine (F.le_opNorm _).trans ?_
    rw [map_sub]
    exact mul_le_mul (by unfold A; linarith) h (norm_nonneg _) hA.le
  have hb (j : J) : |(e (y-x) j : ℝ)| ≤ A*r := by
    have hh := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ A*r)).mp ht j
    rw [Real.norm_eq_abs] at hh
    exact hh
  let a := e.symm (fun j => max (e (y-x) j) 0)
  let b := e.symm (fun j => max (-(e (y-x) j)) 0)
  have ha (j : J) : (e (y-x) j).natAbs ≤ ⌊A*r⌋₊ :=
    Nat.le_floor (by simpa using hb j)
  refine ⟨hb,a,?_,b,?_,?_⟩
  · rw [mem_cube_coords]
    intro j
    simp only [a,e.apply_symm_apply]
    have := ha j
    omega
  · rw [mem_cube_coords]
    intro j
    simp only [b,e.apply_symm_apply]
    have := ha j
    omega
  · apply e.injective
    funext j
    simp only [a,b,map_sub,e.apply_symm_apply,Pi.sub_apply]
    omega

/-- A polyhedral subset of the lattice expressed by finitely many closed cuts. -/
def CutRegion (k : ℕ) (I : Set (𝓞 K)) : Prop :=
  ∃ q : Fin k → LinearCut K, ∀ n, n ∈ I ↔ ∀ j, cutAt (q j) n

theorem CutRegion.shift_error (e : Coordinates K) {N R k : ℕ} (hR : 0 < R) (hr : R ≤ N)
    (z : 𝓞 K) {I : Set (𝓞 K)} (hi : CutRegion k I) :
    ∃ E : Finset (𝓞 K), (E.card:ℝ) ≤ (k:ℝ)*10^dK*R*(N:ℝ)^(dK-1) ∧
      ∀ n ∉ E, (∀ j, |(e (n-z) j:ℝ)| ≤ N) →
        ∀ a ∈ cube e R, ∀ b ∈ cube e R, (n+a-b ∈ I ↔ n ∈ I) := by
  obtain ⟨q,hq⟩ := hi
  obtain ⟨D,hD,hs⟩ := cut_shift_error e (hR.trans_le hr) hR hr
    (fun j => pullCut 1 z (q j))
  refine ⟨D.image (z+·),?_,?_⟩
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans hD
  intro n hn hc a ha b hb
  have hd : n-z ∉ D := fun h => hn (Finset.mem_image.mpr ⟨n-z,h,by abel⟩)
  have ht := hs (n-z) hc hd a ha b hb
  simp only [pullCut_iff,one_mul,show z+(n-z+a-b) = n+a-b by abel,
    show z+(n-z) = n by abel] at ht
  rwa [hq,hq]

end SarnakK.PrimeTransfer
