module

public import SarnakK.SignBridgePhase
public import SarnakK.SignBridgePad
public import SarnakK.SignBridgeReal
public import SarnakK.HeckeBridgeInitial

/-!
# Local words of an aligned sign test

The translated mesh uses an arbitrary representative of its residue.
On this mesh a cell is either absent or reads one original padded word.
The real dictionary only needs the real parts of the complex sources.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke
open scoped BigOperators

variable {I : Type} [Fintype I] (χ : I ↪ 𝓞 K) (f : I → ℝ)

def broadcast (n : 𝓞 K) : ℂ :=
  ∑ i : I, if χ i = n then (f i : ℂ) else 0

omit [NumberField K] in
theorem broadcast_apply (i : I) : broadcast χ f (χ i) = f i := by
  simp [broadcast,χ.injective.eq_iff]

omit [NumberField K] in
theorem broadcast_zero (n : 𝓞 K) (hn : n ∉ Finset.univ.image χ) : broadcast χ f n = 0 := by
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hi =>
    hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))

variable {e : Coordinates K} {P H : ℕ} {A : Finset (𝓞 K)} {z : ModRing K H}
    (hh : 0 < H) (F : ↥(alignedClass H A z) × ↥(cube e H) → ℝ)

theorem broadcast_read (n : 𝓞 K) (hn : reduceMod K H n = z)
    {U : Set (↥(cube e H) → ℂ)}
    (hf : ∀ j, (fun i : ↥(cube e H) => ((F (j,i) : ℝ):ℂ)) ∈ U) :
    SignedAtom U (fun v : ↥(cube e H) => broadcast (address e hh A z) F (n+v.val)) := by
  by_cases ha : n ∈ alignedClass H A z
  · have he (v : ↥(cube e H)) : broadcast (address e hh A z) F (n+v.val) =
        (F (⟨n,ha⟩,v) : ℂ) := broadcast_apply (address e hh A z) F (⟨n,ha⟩,v)
    exact Or.inr (Or.inl (by simp only [he]; exact hf _))
  left
  funext v
  apply broadcast_zero
  intro ht
  obtain ⟨⟨j,i⟩,_,he⟩ := Finset.mem_image.mp ht
  change j.val+i.val = n+v.val at he
  have hj : reduceMod K H j.val = z := (Finset.mem_filter.mp j.property).2
  have he' := congrArg (reduceMod K H) he
  rw [map_add,map_add,hn,hj] at he'
  have hiv : i = v := (cube_reduction_bijective e hh).1 (add_left_cancel he')
  subst i
  exact ha ((add_right_cancel he) ▸ j.property)

def realParts (S : Set (𝓞 K → ℂ)) : Set (𝓞 K → ℂ) :=
  {g | ∃ f ∈ S, ∀ x, g x = ((f x).re : ℂ)}

omit [NumberField K] in
theorem realParts_real (S : Set (𝓞 K → ℂ)) : RealWords (realParts S) := by
  rintro _ ⟨f,_,hf⟩ x
  rw [hf,Complex.ofReal_im]

omit [NumberField K] in
theorem realParts_stable {S : Set (𝓞 K → ℂ)} (hs : AffineStable S) :
    AffineStable (realParts S) := by
  rintro p a _ ⟨f,hf,he⟩
  exact ⟨_,hs p a f hf,fun x => by simp [he]⟩

theorem padded_cut {W : ℕ → Set (ℤ → ℂ)} {r : ℕ} {S : Set (𝓞 K → ℂ)}
    (hs : realParts (sourceWaves K (W r)) ⊆ S)
    (u : AdmissibleTests (pulledTests e W r)) {c : ℂ} (hc : ‖c‖ = 1) :
    (fun x : ↥(cube e H) => ((c * padWord e P u.val x.val).re : ℂ)) ∈ cutWords e S (2*dK) H := by
  let f (x : 𝓞 K) := ((c * u.val x).re : ℂ)
  have hf : f ∈ S := hs ⟨_,translated_source u hc 0,fun x => by simp [f]⟩
  have hg : CutWord S 0 f := clipped_in hf
  have h := hg.clip_cube e P 0
  rw [zero_add] at h
  refine ⟨_,h,fun x => ?_⟩
  simp only [padWord,zero_add,f]
  split <;> simp

end SarnakK.WeightedDescent.Harmonic
