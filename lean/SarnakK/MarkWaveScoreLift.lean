module

public import SarnakK.MarkWaveFibre
public import SarnakK.MarkWaveDual

/-!
# A product lift supplies a competitor with exactly the same cut count

The phase in the test absorbs the sign of the local real pairing.
The global trajectory, phase and ambient cuts returned by the product
problem yield a single global atom.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {n k N : ℕ} {P : Finset (𝓞 K)} {T : Finset Letter}
    {w : Track ↥(cube e N)} {Z : ↥(cube e N) → ℂ} {t : ℝ}
    {d : ↥P} {r : PrimeAlphabet P d}

theorem Fibre.score_lift {G : Fibre K} {S : Set (𝓞 K → ℂ)} (hs : G.waves ⊆ S)
    (hn : 0 < n) (hw : ∀ v, w.read (w.atSite v) = ((n:ℝ)⁻¹ • Z) v)
    (h : (G.problem k P w).good t d r) {g : 𝓞 K → ℂ}
    (hg : g ∈ G.waves) (B : Fin k → LinearCut K) {f : Slice (cubeClasses e P N) d r → ℂ}
    (hf : ∀ v, f v = if ∀ i, cutAt (B i) v.val.val then
      g (sliceShift P (cubePoints e N) d r v) else 0) :
    ∃ b ∈ cutWords e S k N,
      |score f (sliceWord (cubeClasses e P N) d r Z)| ≤
        fraction (cubeClasses e P N) d r * |score b Z| + n*t*size (cubeClasses e P N) d r := by
  obtain ⟨c,hc,hc'⟩ := score_phase f (sliceWord (cubeClasses e P N) d r Z)
  obtain ⟨z,hz,_,⟨x,hx,rfl⟩,he⟩ := hg
  have hp : ‖c*z‖ = 1 := by rw [norm_mul,hc,hz,one_mul]
  let y := fun v : Slice (cubeClasses e P N) d r =>
    (w.atSite v.val,x (sliceShift P (cubePoints e N) d r v))
  obtain ⟨a,⟨x',hx',ha⟩,h₁⟩ := h (G.evaluate w (c*z) B)
    ⟨_,hp,B,rfl⟩ y ⟨x,hx,fun _ => rfl⟩
  let b := fun v => if ∀ i, cutAt (B i) v then c*z*G.read (x' v) else 0
  have hb : CutWord S k b :=
    ⟨_,hs ⟨c*z,hp,G.read ∘ x',⟨x',hx',rfl⟩,fun _ => rfl⟩,B,fun _ => rfl⟩
  refine ⟨fun v => b v.val,⟨b,hb,fun _ => rfl⟩,local_to_global hn hc' ?_⟩
  simpa only [Fibre.evaluate,y,ha,hw,hf,he,b,Function.comp_apply,mul_ite,mul_zero,mul_assoc] using h₁

theorem alphabet_lift (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hn : 0 < n) (ht : 0 ≤ t) (hw : ∀ v, w.read (w.atSite v) = ((n:ℝ)⁻¹ • Z) v)
    (h : ∀ i : Option ↥T, ((Fibre.family e T i).problem k P w).good t d r)
    {f : Slice (cubeClasses e P N) d r → ℂ}
    (hf : f ∈ cutRows e (latticeWaves e T) k P N d r) :
    ∃ b ∈ insert 0 (cutWords e (latticeWaves e T) k N),
      |score f (sliceWord (cubeClasses e P N) d r Z)| ≤
        fraction (cubeClasses e P N) d r * |score b Z| + n*t*size (cubeClasses e P N) d r := by
  obtain ⟨g,hg,B,hB⟩ := row_atom hp d r hf
  rcases Fibre.family_cases hg with rfl|⟨i,hi⟩
  · refine ⟨0,Set.mem_insert _ _,?_⟩
    have hz : f = 0 := funext fun v => by simp [hB]
    rw [hz,score_zero,score_zero,abs_zero,mul_zero,zero_add]
    exact mul_nonneg (by positivity) (size_nonneg ..)
  obtain ⟨b,hb,he⟩ := Fibre.score_lift (Fibre.family_subset i) hn hw (h i) hi B hB
  exact ⟨b,Set.mem_insert_of_mem _ hb,he⟩

end SarnakK.PrimeTransfer.MarkWave
