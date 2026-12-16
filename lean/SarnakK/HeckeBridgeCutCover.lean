module

public import SarnakK.HeckeBridgeTrace
public import SarnakK.HeckeBridgePieceCover

/-!
# Polynomial nets survive affine cuts and pullback

A label consists of a wave name and the traces of the half-spaces.
Each label is decoded to a genuine member of the enlarged family.
There is no approximation of membership at a boundary.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S D : Set (𝓞 K → ℂ)} {k l h m : ℕ}

theorem cutWords_unit (hu : ∀ g ∈ S, ∀ x, ‖g x‖ ≤ 1) :
    ∀ w ∈ cutWords e S k h, ∀ x, ‖w x‖ ≤ 1 := by
  rintro w ⟨f,⟨g,hg,q,hq⟩,hw⟩ x
  rw [hw,hq]
  split
  · exact hu g hg _
  simp

theorem cutWords_neg (hs : AffineStable S) :
    ∀ w ∈ cutWords e S k h, -w ∈ cutWords e S k h := by
  rintro w ⟨f,hf,hw⟩
  exact ⟨-f,hf.neg hs,fun v => by simp [hw]⟩

omit [NumberField K] in
theorem CutWord.mono {f : 𝓞 K → ℂ} (hf : CutWord S k f) (hs : S ⊆ D) (hkl : k ≤ l) :
    CutWord D l f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hkl
  obtain ⟨g,hg,q,hq⟩ := hf
  let r : Fin m → LinearCut K := fun _ => (0,0)
  refine ⟨g,hs hg,Fin.append q r,?_⟩
  intro x
  have hr : ∀ i, cutAt (r i) x := by simp [r,cutAt]
  simp only [Fin.forall_fin_add (fun i => cutAt (Fin.append q r i) x),Fin.append_left,
    Fin.append_right,hr,hq]
  simp

theorem cutWords_mono (hs : S ⊆ D) (hkl : k ≤ l) :
    cutWords e S k h ⊆ cutWords e D l h := by
  rintro _ ⟨f,hf,hw⟩
  exact ⟨f,hf.mono hs hkl,hw⟩

def traceName (e : Coordinates K) (h : ℕ) (q : LinearCut K) : ↥(cutTraces e h) :=
  ⟨cutTrace (fun v : ↥(cube e h) => v.val) q,q,rfl⟩

def decodeName (e : Coordinates K) (h : ℕ) (s : ↥(cutTraces e h)) : LinearCut K :=
  Classical.choose s.property

def cutLabel (e : Coordinates K) (h : ℕ) (w : 𝓞 K → ℂ)
    (q : Fin k → ↥(cutTraces e h)) (v : ↥(cube e h)) : ℂ :=
  if ∀ i, v ∈ (q i).val then w v.val else 0

theorem cutLabel_mem {w : 𝓞 K → ℂ} (hw : w ∈ S) (q : Fin k → ↥(cutTraces e h)) :
    cutLabel e h w q ∈ cutWords e S k h := by
  let f (x : 𝓞 K) := if ∀ i, cutAt (decodeName e h (q i)) x then w x else 0
  refine ⟨f,⟨w,hw,fun i => decodeName e h (q i),fun _ => rfl⟩,?_⟩
  intro v
  have he (i) : cutAt (decodeName e h (q i)) v.val ↔ v ∈ (q i).val := by
    have hc : cutTrace (fun v : ↥(cube e h) => v.val) (decodeName e h (q i)) =
        (q i).val := Classical.choose_spec (q i).property
    rw [← hc,mem_cutTrace]
  simp only [f,cutLabel,he]

abbrev CutCode (e : Coordinates K) (h k : ℕ) (J : Type) :=
  Option (J × (Fin k → ↥(cutTraces e h)))

def cutCover {J : Type} {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : AffineStable S)
    (hu : ∀ g ∈ S, ∀ x, ‖g x‖ ≤ 1)
    (w : J → AdmissibleTests S)
    (hw : ∀ u : AdmissibleTests S, ∃ j, ∀ x ∈ cube e h, ‖u.val x - (w j).val x‖ ≤ ρ) :
    SignedCover (cutWords e S k h) (CutCode e h k J) ρ where
  word
    | none => 0
    | some (j,q) => cutLabel e h (w j).val q
  cost := by
    rintro (_ | ⟨j,q⟩)
    · exact WaveCost.increase zero_le_one WaveCost.zero
    exact WaveCost.atom (cutLabel_mem (w j).property.1 q)
  cover := by
    intro u hu'
    rcases hu' with rfl|hu'
    · exact ⟨none,fun v => by simpa using hρ⟩
    have hm : u ∈ cutWords e S k h :=
      hu'.elim id (fun hn => neg_neg u ▸ cutWords_neg hs _ hn)
    obtain ⟨f,⟨g,hg,q,hq⟩,hf⟩ := hm
    obtain ⟨j,hj⟩ := hw ⟨g,hg,hu g hg⟩
    refine ⟨some (j,fun i => traceName e h (q i)),?_⟩
    intro v
    simp only [hf,hq,cutLabel,traceName,mem_cutTrace]
    split
    · rw [norm_sub_rev]
      exact hj _ v.property
    simpa using hρ

theorem CubeCodes.cut (hc : CubeCodes e S m) (hs : AffineStable S)
    (hu : ∀ g ∈ S, ∀ x, ‖g x‖ ≤ 1) (k : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∃ (T : Type) (_ : Fintype T),
      Fintype.card T ≤ h^(m+maskDegree dK*k+1) ∧
      Nonempty (SignedCover (cutWords e S k h) T (h : ℝ)⁻¹) := by
  filter_upwards [hc,eventually_ge_atTop 2] with h hn hh
  obtain ⟨J,hJ,hcard,w,hw⟩ := hn
  let _ := hJ
  refine ⟨CutCode e h k J,inferInstance,?_,⟨cutCover (by positivity) hs hu w hw⟩⟩
  have h₁ : 1 ≤ h := by omega
  have ht := Nat.mul_le_mul hcard (Nat.pow_le_pow_left (cutTraces_polynomial e hh) k)
  rw [← pow_mul,← pow_add] at ht
  simp only [CutCode,Fintype.card_option,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [pow_succ]
  exact (Nat.add_le_add ht (one_le_pow₀ h₁)).trans
    (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hh)

end SarnakK.PrimeTransfer
