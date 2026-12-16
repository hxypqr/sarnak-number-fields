module

public import SarnakK.RowSignDetect
public import SarnakK.RowSignRotate
public import SarnakK.HeckeBridgeInterval
public import SarnakK.MarkWaveModels

/-!
# Global complex detection with a fixed finite list of lattice waves
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField Filter PrimeTransfer PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

/-- Restriction to the whole upper cube. No cutoff is imposed. -/
def latticeProbes (e : Coordinates K) (T : Finset Letter) (N : ℕ) :
    Set (↥(cube e N) → ℂ) :=
  {w | ∃ g ∈ latticeWaves e T, ∀ v, w v = g v.val}

theorem latticeProbes_unit {e : Coordinates K} {T : Finset Letter} {N : ℕ}
    {w : ↥(cube e N) → ℂ} (hw : w ∈ latticeProbes e T N) : unit w := by
  obtain ⟨g,hg,h⟩ := hw
  intro v
  rw [h]
  exact lattice_unit _ hg _

def Letter.conjugate (b : Letter) : Letter :=
  ⟨b.data,fun x => conj (b.F x),b.obs.conjugate⟩

def withConjugates (T : Finset Letter) := T ∪ T.image Letter.conjugate

theorem withConjugates_mem {T : Finset Letter} {v : ℤ → ℂ} (hv : v ∈ signals T) :
    v ∈ signals (withConjugates T) ∧ (fun x => conj (v x)) ∈ signals (withConjugates T) := by
  obtain ⟨b,hb,x,hx,rfl⟩ := Set.mem_iUnion₂.mp hv
  refine ⟨Set.mem_iUnion₂.mpr ⟨b,Finset.mem_union_left _ hb,_,hx,rfl⟩,
    Set.mem_iUnion₂.mpr ⟨b.conjugate,Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hb),_,hx,rfl⟩⟩

theorem pulled_lattice_probe (e : Coordinates K) (N : ℕ) {T : ℕ → Finset Letter}
    {k : ℕ} {v : 𝓞 K → ℂ} (hv : v ∈ pulledTests e (fun j => signals (T j)) k)
    (c : ℂ) (hc : ‖c‖ = 1) :
    (fun i : ↥(cube e N) => c * v i.val) ∈ latticeProbes e (withConjugates (T k)) N ∧
    (fun i : ↥(cube e N) => c * conj (v i.val)) ∈ latticeProbes e (withConjugates (T k)) N := by
  have h (f : 𝓞 K → ℂ) (hf : f ∈ sourceWaves K (signals (withConjugates (T k)))) :
      (fun i : ↥(cube e N) => c * f i.val) ∈ latticeProbes e (withConjugates (T k)) N :=
    ⟨_,lattice_phases c hc _ (lattice_source e _ hf),fun _ => rfl⟩
  rcases hv with rfl|⟨H,w,hw,rfl⟩
  · have h₀ : (0 : 𝓞 K → ℂ) ∈ sourceWaves K (signals (withConjugates (T k))) :=
      ⟨by simp,Or.inl rfl⟩
    simpa using And.intro (h _ h₀) (h _ h₀)
  have h' (z : ℤ → ℂ) (hz : z ∈ signals (withConjugates (T k))) :
      (fun i : ↥(cube e N) => c * z (digitMap e H i.val)) ∈ latticeProbes e (withConjugates (T k)) N :=
    h _ ⟨fun _ => signals_unit hz _,Or.inr ⟨1,norm_one,
      Or.inr ⟨z,hz,digitMap e H,0,fun x => by simp⟩⟩⟩
  exact ⟨h' _ (withConjugates_mem hw).1,h' _ (withConjugates_mem hw).2⟩

theorem CofinalInverse.global_probe (h : CofinalInverse) (e : Coordinates K)
    {s : ℕ} (hs : 2 ≤ s) {η : ℝ} (hη : 0 < η) :
    ∃ T : Finset Letter, ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ N : ℕ in atTop,
      GlobalProbe e N s (latticeProbes e T N) η τ := by
  obtain ⟨T,hT⟩ := h.interval
  obtain ⟨k,δ,hδ,hd⟩ := complex_detection_of_interval e hs (hT s hs) hη
  refine ⟨withConjugates (T k),2*δ,by positivity,?_⟩
  filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with N hN hp
  intro F hF hu
  have h₁ (x : 𝓞 K) : ‖extendWord F x‖ ≤ 1 := by
    by_cases hx : x ∈ cube e N
    · exact extendWord_unit hF _ hx
    · rw [extendWord,dite_eq_right hx,norm_zero]
      exact zero_le_one
  obtain ⟨v,hv,_,he⟩ := hN _ h₁ hu
  have hc : 0 < (cube e N).card := by rw [card_cube]; positivity
  obtain ⟨w,hw,hscore⟩ := score_component_word F v (pulled_lattice_probe e N hv) hc he
  exact ⟨w,hw,latticeProbes_unit hw,by rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]⟩

end SarnakK.Malcev
