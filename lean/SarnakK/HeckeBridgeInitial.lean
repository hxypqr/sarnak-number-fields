module

public import SarnakK.HeckeBridgeCutCover
public import SarnakK.HeckeBridgeWords
public import SarnakK.DigitInverse

/-!
# Initial words from the one-dimensional inverse family

The digit map is additive. After moving a clipped patch to an aligned
block, its argument is the sum of an integer offset and an additive
map into the integers. One cube cutoff suffices for the whole patch.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter Hecke
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

/-- The norm condition is on the composed wave, allowing a source
observable bounded only along its actual integer arguments. -/
def sourceWaves (K : Type) [Field K] [NumberField K] (U : Set (ℤ → ℂ)) :
    Set (𝓞 K → ℂ) :=
  {f | (∀ x, ‖f x‖ ≤ 1) ∧ (f = 0 ∨ ∃ c : ℂ, ‖c‖ = 1 ∧
    (f = (fun _ => c) ∨ ∃ w ∈ U, ∃ (q : 𝓞 K →+ ℤ) (z : ℤ), ∀ x, f x = c*w (z+q x)))}

variable {U : Set (ℤ → ℂ)} {e : Coordinates K} {h H k : ℕ} {S : Set (𝓞 K → ℂ)}

theorem sourceWaves_unit : ∀ f ∈ sourceWaves K U, ∀ x, ‖f x‖ ≤ 1 := fun _ h => h.1

theorem sourceWaves_one : (1 : Test) ∈ sourceWaves K U :=
  ⟨by simp,Or.inr ⟨1,norm_one,Or.inl rfl⟩⟩

theorem sourceWaves_stable : AffineStable (sourceWaves K U) := by
  intro p a f hf
  refine ⟨fun x => (norm_neg _).trans_le (hf.1 _),?_⟩
  rcases hf.2 with rfl|⟨c,hc,hc'⟩
  · left
    funext x
    simp
  right
  refine ⟨-c,(norm_neg _).trans hc,?_⟩
  rcases hc' with rfl|⟨w,hw,q,z,hq⟩
  · exact Or.inl rfl
  refine Or.inr ⟨w,hw,q.comp (AddMonoidHom.mulLeft p),z+q a,?_⟩
  intro x
  change -f (a+p*x) = -c * w (z + q a + q (p*x))
  rw [hq,map_add,add_assoc,neg_mul]

theorem cutWords_one (hs : (1 : Test) ∈ S) :
    (1 : ↥(cube e h) → ℂ) ∈ cutWords e S k h := by
  refine ⟨1,⟨1,hs,fun _ => (0,0),?_⟩,fun _ => rfl⟩
  intro x
  simp [cutAt]

theorem translated_source {W : ℕ → Set (ℤ → ℂ)} {r : ℕ}
    (u : AdmissibleTests (pulledTests e W r)) {c : ℂ} (hc : ‖c‖ = 1) (a : 𝓞 K) :
    (fun x => c*u.val (a+x)) ∈ sourceWaves K (W r) := by
  refine ⟨fun x => ?_,?_⟩
  · rw [norm_mul,hc,one_mul]
    exact u.property.2 _
  rcases u.property.1 with hz|⟨m,w,hw,he⟩
  · left
    funext x
    simp [hz]
  right
  refine ⟨c,hc,Or.inr ⟨w,hw,digitMap e m,digitMap e m a,?_⟩⟩
  intro x
  simp only [he,map_add]

theorem pieceWords_source {W : ℕ → Set (ℤ → ℂ)} {r : ℕ} (hk : 2*dK ≤ k)
    (hs : sourceWaves K (W r) ⊆ S) :
    pieceWords e (pulledTests e W r) H h ⊆ cutWords e S k h := by
  rintro _ ⟨a,b,c,u,hc,rfl⟩
  let z := a.val - b.val
  let g (x : 𝓞 K) := c*u.val (z+x)
  have hg : CutWord (sourceWaves K (W r)) 0 g :=
    ⟨g,translated_source u hc z,Fin.elim0,fun x => by simp⟩
  have ht := hg.clip_cube e H z
  exact ⟨_,ht.mono hs (by simpa using hk),fun _ => rfl⟩

theorem AnnulusGrid.initial {L Y C δ : ℝ} (G : AnnulusGrid e L Y h C δ)
    {W : ℕ → Set (ℤ → ℂ)} {r : ℕ} (hk : 2*dK ≤ k)
    (hs : sourceWaves K (W r) ⊆ S) {F : Test} (hh : h ≤ H)
    (hout : ∀ x ∉ annulus K L (h*Y), F x = 0) (hf : LocalPieces e (pulledTests e W r) H F) :
    F ∈ G.words (cutWords e S k h) := by
  refine ⟨G.toGrid.read F,?_,G.toGrid.write_read (G.covers hout)⟩
  intro y
  have h := local_piece hf hh ((h:𝓞 K)*y.val)
  exact h.imp_right (Or.imp (fun h => pieceWords_source hk hs h)
    (fun h => pieceWords_source hk hs h))

end SarnakK.PrimeTransfer
