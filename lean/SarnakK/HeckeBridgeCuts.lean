module

public import SarnakK.RaisingBridgeReverse

/-!
# Affine pullback of words with a bounded number of cuts

One address test can be written as membership in a single translated
cube. Its trace costs two linear inequalities per coordinate. All
multiplications and translations below take place in the integer ring.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

abbrev LinearCut (K : Type) [Field K] := (𝓞 K →+ ℝ) × ℝ

def cutAt (q : LinearCut K) (x : 𝓞 K) : Prop := q.2 ≤ q.1 x

def pullCut (p a : 𝓞 K) (q : LinearCut K) : LinearCut K :=
  (q.1.comp (AddMonoidHom.mulLeft p),q.2 - q.1 a)

omit [NumberField K] in
theorem pullCut_iff (p a x : 𝓞 K) (q : LinearCut K) :
    cutAt (pullCut p a q) x ↔ cutAt q (a+p*x) := by
  change q.2 - q.1 a ≤ q.1 (p*x) ↔ q.2 ≤ q.1 (a+p*x)
  rw [map_add,sub_le_iff_le_add']

def AffineStable (S : Set Test) : Prop :=
  ∀ p a : 𝓞 K, ∀ f ∈ S, (fun x => -f (a+p*x)) ∈ S

def CutWord (S : Set Test) (k : ℕ) (f : Test) : Prop :=
  ∃ g ∈ S, ∃ q : Fin k → LinearCut K, ∀ x,
    f x = if ∀ i, cutAt (q i) x then g x else 0

def cutWords (e : Coordinates K) (S : Set Test) (k h : ℕ) :
    Set (↥(cube e h) → ℂ) :=
  {w | ∃ f, CutWord S k f ∧ ∀ v, w v = f v.val}

variable {S : Set (𝓞 K → ℂ)} {k h N : ℕ} {f : 𝓞 K → ℂ}

omit [NumberField K] in
theorem AffineStable.neg (h : AffineStable S) : ∀ g ∈ S, -g ∈ S := by
  intro g hg
  change (fun x => -g x) ∈ S
  simpa only [one_mul,zero_add] using h 1 0 g hg

omit [NumberField K] in
theorem CutWord.neg (hf : CutWord S k f) (hs : AffineStable S) : CutWord S k (-f) := by
  obtain ⟨g,hg,q,h⟩ := hf
  refine ⟨-g,hs.neg g hg,q,?_⟩
  intro x
  rw [Pi.neg_apply,h]
  split <;> simp

omit [NumberField K] in
theorem CutWord.precompose (hf : CutWord S k f) (hs : AffineStable S) (p a : 𝓞 K) :
    CutWord S k (fun x => -f (a+p*x)) := by
  obtain ⟨g,hg,q,h⟩ := hf
  refine ⟨_,hs p a g hg,fun i => pullCut p a (q i),?_⟩
  intro x
  simp only [pullCut_iff,h]
  split <;> simp

omit [NumberField K] in
theorem CutWord.clip (hf : CutWord S k f) {l : ℕ} (r : Fin l → LinearCut K) :
    CutWord S (k+l) (fun x => if ∀ i, cutAt (r i) x then f x else 0) := by
  obtain ⟨g,hg,q,h⟩ := hf
  refine ⟨g,hg,Fin.append q r,?_⟩
  intro x
  simp only [Fin.forall_fin_add (fun i => cutAt (Fin.append q r i) x),
    Fin.append_left,Fin.append_right,h]
  split_ifs <;> grind

def coordForm (e : Coordinates K) (i : Fin dK) : 𝓞 K →+ ℝ where
  toFun x := (e x i : ℝ)
  map_zero' := by simp
  map_add' x y := by simp

theorem cube_cuts (e : Coordinates K) (h : ℕ) :
    ∃ q : Fin (2*dK) → LinearCut K, ∀ x, (∀ i, cutAt (q i) x) ↔ x ∈ cube e h := by
  rw [two_mul]
  let lo (i : Fin dK) : LinearCut K := (coordForm e i,0)
  let hi (i : Fin dK) : LinearCut K := (-coordForm e i,1-h)
  refine ⟨Fin.append lo hi,?_⟩
  intro x
  rw [Fin.forall_fin_add,mem_cube_coords]
  simp only [Fin.append_left,Fin.append_right,cutAt,lo,hi,coordForm,
    AddMonoidHom.neg_apply,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  constructor
  · rintro ⟨hl,hu⟩ i
    have ht : 1-(h:ℤ) ≤ -e x i := by exact_mod_cast hu i
    exact ⟨by exact_mod_cast hl i,by omega⟩
  intro he
  refine ⟨fun i => by exact_mod_cast (he i).1,fun i => ?_⟩
  have ht := (he i).2
  exact_mod_cast (show 1-(h:ℤ) ≤ -e x i by omega)

theorem CutWord.clip_cube (hf : CutWord S k f) (e : Coordinates K)
    (h : ℕ) (a : 𝓞 K) :
    CutWord S (k+2*dK) (fun x => if a+x ∈ cube e h then f x else 0) := by
  obtain ⟨q,hq⟩ := cube_cuts e h
  simpa only [pullCut_iff,one_mul,hq] using hf.clip (fun i => pullCut 1 a (q i))

theorem address_iff (e : Coordinates K) (hh : 0 < h) (x j : 𝓞 K) :
    address e h x = j ↔ x - h • j ∈ cube e h := by
  constructor
  · rintro rfl
    exact tile_position e hh x
  intro hx
  simpa only [add_sub_cancel] using cube_address e hh j ⟨_,hx⟩

theorem tilePiece_cut (e : Coordinates K) (hh : 0 < h) (hs : AffineStable S)
    {I : Type} (u : I → 𝓞 K) (a : ↥(cube e h)) {M : ℝ}
    (j : ↥(tiles e (M+1))) {b : ↥(cube e h) → ℂ} (hb : b ∈ cutWords e S k h) :
    ∃ g, CutWord S (k+2*dK) g ∧ tilePiece e hh u a j b = g ∘ u := by
  obtain ⟨f,hf,hb⟩ := hb
  let z := a.val - h • j.val
  refine ⟨_,(hf.precompose hs 1 z).clip_cube e h z,?_⟩
  funext i
  simp only [tilePiece,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,hb,one_mul]
  have he : z+u i = a.val+u i-h • j.val := by unfold z; abel
  simp only [he,← address_iff e hh]
  split
  · rename_i h'
    rw [position,h']
  rfl

theorem pullPieces_cut (e : Coordinates K) (hN : 0 < N) (hs : AffineStable S)
    (p : 𝓞 K) (M : ℝ) :
    PullPieces e hN p M 1 (cutWords e S (k+2*dK) h) (cutWords e S k N) := by
  intro a j b hb
  obtain ⟨f,hf,he⟩ := tilePiece_cut e hN hs (fun v : ↥(cube e h) => p*v.val) a j hb
  rw [he]
  apply WaveCost.atom
  refine ⟨_,(hf.precompose hs p 0).neg hs,?_⟩
  intro v
  simp

end SarnakK.PrimeTransfer
