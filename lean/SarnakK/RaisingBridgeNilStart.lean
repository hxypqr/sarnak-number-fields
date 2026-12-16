module

public import SarnakK.RaisingBridgeNilSize
public import SarnakK.RaisingBridgeGraphSlide

/-!
# Interpreting the initial local words as variable polynomial tests

The original support is intersected with the coordinate cube before
the observable is separated from its phase. A zero value of the
observable does not impose any additional geometric cut.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

variable {e : Coordinates K} {T : Finset Letter} {d : Grades}
    {k r s D H : ℕ} {z : 𝓞 K} {f : 𝓞 K → ℂ}

theorem LetterBounds.atom (h : LetterBounds T d r s D)
    (hf : f ∈ weightedWaves e T d) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ g, NilAtom e r s D g ∧ ∀ n, f n = a*g n := by
  obtain ⟨a,ha,g,hg,he⟩ := hf
  refine ⟨a,ha,g,?_,he⟩
  rcases hg with hw|hw
  · obtain ⟨b,hb,x,hx,rfl⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨M,hM⟩ := h.size b hb
    exact Or.inr ⟨b,M,h.dim b hb,hM,x,fun i => (hx i).raise (h.grades b hb i),rfl⟩
  rcases hw with rfl|rfl
  · exact Or.inl ⟨1,by simp,fun _ => rfl⟩
  exact Or.inl ⟨0,by simp,fun _ => rfl⟩

theorem LetterBounds.local_atom (h : LetterBounds T d r s D)
    (hf : LocalCut e (weightedWaves e T d) k H z f) :
    ∃ I : Set (𝓞 K), CutRegion (k+2*dK) I ∧
      (∀ n ∈ I, n-z ∈ centredBox e (1*H)) ∧
      ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ g, NilAtom e r s D g ∧
        ∀ n, f n = if n ∈ I then a*g n else 0 := by
  obtain ⟨F,hF,q,hq⟩ := hf.word
  obtain ⟨a,ha,g,hg,he⟩ := h.atom hF
  obtain ⟨w,hw⟩ := cube_cuts e H
  let I := {n | (∀ i, cutAt (q i) n) ∧ n-z ∈ cube e H}
  refine ⟨I,⟨Fin.append q (fun i => pullCut 1 (-z) (w i)),?_⟩,?_,a,ha,g,hg,?_⟩
  · intro n
    rw [Fin.forall_fin_add]
    simp only [I,Set.mem_ofPred_eq,Fin.append_left,Fin.append_right,pullCut_iff,one_mul,
      hw,sub_eq_neg_add]
  · intro n hn
    rw [one_mul,box_le_iff e (Nat.cast_nonneg _)]
    intro i
    obtain ⟨h₁,h₂⟩ := (mem_cube_coords e _ _).mp hn.2 i
    rw [abs_of_nonneg (by exact_mod_cast h₁ : (0:ℝ) ≤ e (n-z) i)]
    exact_mod_cast h₂.le
  intro n
  by_cases hn : n ∈ I
  · rw [ite_eq_left hn,hq,ite_eq_left hn.1,he]
  rw [ite_eq_right hn]
  by_contra hne
  apply hn
  refine ⟨?_,hf.support n hne⟩
  by_contra h'
  exact hne ((hq n).trans (ite_eq_right h'))

theorem coordinate_spacing (e : Coordinates K) :
    ∃ c : ℝ, 0 < c ∧ ∀ {H N : ℕ}, 0 < H → 0 < N → ∀ {Z : Finset (𝓞 K)},
      SeparatedCentres Z (N*H) →
      ∀ i j : ↥Z, i ≠ j → ∃ l, c*H ≤ |(e (i.val-j.val) l : ℝ)| := by
  obtain ⟨M,hM,h⟩ := centred_embedding_cap e
  refine ⟨(2*M)⁻¹,by positivity,?_⟩
  intro H N hH hN Z hs i j hne
  obtain ⟨φ,hφ⟩ := hs _ i.property _ j.property fun he => hne (Subtype.ext he)
  by_contra! hn
  have hl := h ((2*M)⁻¹*H) (by positivity) (i.val-j.val)
    ((box_le_iff e (by positivity) _).mpr fun l => (hn l).le) φ
  rw [RingOfIntegers.coe_eq_algebraMap,map_sub,map_sub] at hl
  rw [Nat.cast_mul] at hφ
  have ht : (1:ℝ) ≤ N := by exact_mod_cast hN
  have he : M*((2*M)⁻¹*H) = H/2 := by field_simp
  rw [he] at hl
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  linarith only [hl,hφ,hh,le_mul_of_one_le_left hh.le ht]

end SarnakK.PrimeTransfer
