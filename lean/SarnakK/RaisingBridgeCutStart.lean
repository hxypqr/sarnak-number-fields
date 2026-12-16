module

public import SarnakK.HeckeBridgeInitial

/-!
# Initial clipped words with arbitrary complex phases

Translating a word moves its old cuts. The restriction to the
initial cube then costs exactly two new cuts per coordinate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {S : Set (𝓞 K → ℂ)} {k : ℕ}

def PhaseStable (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ c : ℂ, ‖c‖ = 1 → ∀ f ∈ S, (fun x => c*f x) ∈ S

theorem sourceWaves_phase {U : Set (ℤ → ℂ)} : PhaseStable (sourceWaves K U) := by
  intro c hc f hf
  refine ⟨fun x => by rw [norm_mul,hc,one_mul]; exact hf.1 x,?_⟩
  rcases hf.2 with rfl|⟨a,ha,h⟩
  · exact Or.inl (by ext; simp)
  refine Or.inr ⟨c*a,by rw [norm_mul,hc,ha,one_mul],?_⟩
  rcases h with rfl|⟨w,hw,q,z,hq⟩
  · exact Or.inl rfl
  exact Or.inr ⟨w,hw,q,z,fun x => by simp only [hq,mul_assoc]⟩

omit [NumberField K] in
theorem CutWord.phase {c : ℂ} {f : 𝓞 K → ℂ} (hf : CutWord S k f)
    (hs : PhaseStable S) (hc : ‖c‖ = 1) : CutWord S k (fun x => c*f x) := by
  obtain ⟨g,hg,q,h⟩ := hf
  refine ⟨_,hs c hc g hg,q,?_⟩
  intro x
  simp only [h]
  split <;> simp

theorem pieceWords_cut (e : Coordinates K) (hs : AffineStable S)
    (hp : PhaseStable S) (k : ℕ) (H h : ℕ) :
    pieceWords e {f | CutWord S k f} H h ⊆ cutWords e S (k+2*dK) h := by
  rintro _ ⟨a,b,c,w,hc,rfl⟩
  let z := a.val-b.val
  have hw : CutWord S k w.val := w.property.1
  have ht : CutWord S k (fun x => c*w.val (z+x)) := by
    simpa only [Pi.neg_apply,one_mul,neg_neg] using ((hw.precompose hs 1 z).neg hs).phase hp hc
  exact ⟨_,ht.clip_cube e H z,fun _ => rfl⟩

theorem phase_start (e : Coordinates K) (hs : AffineStable S) (hp : PhaseStable S) :
    ∀ k : ℕ, ∃ j : ℕ, ∀ H h : ℕ, pieceWords e {f | CutWord S k f} H h ⊆ cutWords e S j h :=
  fun k => ⟨k+2*dK,pieceWords_cut e hs hp k⟩

end SarnakK.PrimeTransfer
