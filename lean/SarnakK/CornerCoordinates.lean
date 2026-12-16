module

public import SarnakK.CornerLift
public import SarnakK.RowSignBoundary

/-!
# A common modulus for the support and all the lifted faces
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open DifferenceLaw
open scoped ComplexConjugate
variable {N H s : ℕ} {B : Finset (𝓞 K)}

theorem faceSum_bound (e : Coordinates K) {t : List (𝓞 K)}
    (hu : ∀ a ∈ t, ∀ j, (e a j).natAbs ≤ N) (b : Fin s → Bool) (j) :
    (e (faceSum b t) j).natAbs ≤ s * N := by
  induction s generalizing t with
  | zero => simp [faceSum]
  | succ s ih =>
    have hm : (e (t.headD 0) j).natAbs ≤ N := by
      cases t with
      | nil => simp
      | cons a t => exact hu a (by simp) j
    have ht := ih (t := t.tail) (fun a ha => hu a (List.mem_of_mem_tail ha))
      (fun i => b i.succ)
    rw [faceSum,map_add,Pi.add_apply,Nat.succ_mul]
    split
    · omega
    · simp only [map_zero,Pi.zero_apply]; omega

def cornerModulus (s N : ℕ) := 8 * ((2*s+3)*N)

set_option maxHeartbeats 1300000 in
theorem corner_embedding (e : Coordinates K)
    (hN : 0 < N) (hl : H ≤ N) (hb : ∀ x ∈ B, ∀ j, |(e x j:ℝ)| ≤ N) (s : ℕ) :
    let ρ := (reduceMod K (cornerModulus s N)).toAddMonoidHom
    PreservesDiff B ρ ∧ Set.InjOn ρ (cube e H : Set (𝓞 K)) ∧
      ∃ L, FitsCorners B (cube e H) s ρ L := by
  intro ρ
  let M := (2*s+3)*N
  have hM : M = s * (2*N) + 3*N := by unfold M; ring
  have hb' (x) (hx : x ∈ B) (j) : (e x j).natAbs ≤ N := by
    have h : |e x j| ≤ (N:ℤ) := by exact_mod_cast hb x hx j
    have := abs_le.mp h
    omega
  have hc (x) (hx : x ∈ cube e H) (j) : (e x j).natAbs ≤ N := by
    have := (mem_cube_coords e H x).mp hx j
    omega
  have hq : 2*(2*M+1) ≤ cornerModulus s N := by change 2*(2*M+1) ≤ 8*M; omega
  have hpres (U : Finset (𝓞 K)) (hU : ∀ x ∈ U, ∀ j, (e x j).natAbs ≤ M) :
      PreservesDiff U ρ := by
    refine preservesDiff_of_bound e U (fun _ => -(M:ℤ)) hq ?_
    intro x hx j
    have := hU x hx j
    omega
  let D := centredBox e M
  have hD (x) : x ∈ D ↔ ∀ j, (e x j).natAbs ≤ M := by
    simp [D,mem_centredBox]
  have hi := (hpres D fun _ hx => (hD _).mp hx).injOn
  let L (y : ModRing K (cornerModulus s N)) : 𝓞 K :=
    if h : ∃ z ∈ D, ρ z = y then h.choose else 0
  have hL (z) (hz : ∀ j, (e z j).natAbs ≤ M) : L (ρ z) = z := by
    have hn := (hD z).mpr hz
    have hp : ∃ w ∈ D, ρ w = ρ z := ⟨z,hn,rfl⟩
    unfold L
    rw [dite_eq_left hp]
    exact hi hp.choose_spec.1 hn hp.choose_spec.2
  refine ⟨hpres B fun x hx j => (hb' x hx j).trans (by omega),
    (hpres _ fun x hx j => (hc x hx j).trans (by omega)).injOn, L,?_⟩
  intro x hx
  refine ⟨hL x fun j => (hb' x hx j).trans (by omega), ?_,?_⟩
  · intro a ha b hb
    apply hL
    intro j
    simp only [map_add,map_sub,Pi.add_apply,Pi.sub_apply]
    have := hb' x hx j
    have := hc a ha j
    have := hc b hb j
    omega
  · intro t _ ht b
    apply hL
    intro j
    have hg (a) (ha : a ∈ t) (i) : (e a i).natAbs ≤ 2*N := by
      have hu := hc _ (ht a ha) i
      rw [map_add,Pi.add_apply] at hu
      have := hb' x hx i
      omega
    have := faceSum_bound e hg b j
    have := hb' x hx j
    rw [map_add,Pi.add_apply]
    omega

end SarnakK.PrimeTransfer.MarkWave
