module

public import SarnakK.MarkWaveModels

/-!
# Coordinatewise polynomial degree bounds

The individual degree limits are allowed to grow along a filtration.
The associated dictionary lies between the source dictionary and
a uniform-degree dictionary for the same observables.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {T : Finset Letter} {r : ℕ}

abbrev Grades := ∀ b : Letter, Fin b.data.dim → ℕ

def GradedPath (e : Coordinates K) (w : Fin r → ℕ) (x : 𝓞 K → Space r) : Prop :=
  ∀ j, (Terms.monomials e (w j)).Spans (fun v => x v j)

theorem GradedPath.affine {w : Fin r → ℕ} {x : 𝓞 K → Space r}
    (hx : GradedPath e w x) (p : 𝓞 K →+ 𝓞 K) (a : 𝓞 K) :
    GradedPath e w (fun v => x (a+p v)) := fun i => (hx i).affine p a

theorem GradedPath.uniform {w : Fin r → ℕ} {x : 𝓞 K → Space r} (hx : GradedPath e w x) :
    LatticeTrajectory e (Finset.univ.sup w) x :=
  fun i => (hx i).raise (Finset.le_sup (Finset.mem_univ i))

def weightedSignals (e : Coordinates K) (d : Grades) (b : Letter) : Set (𝓞 K → ℂ) :=
  {f | ∃ x : 𝓞 K → Space b.data.dim, GradedPath e (d b) x ∧ f = b.F ∘ x}

def weightedWaves (e : Coordinates K) (T : Finset Letter) (d : Grades) : Set (𝓞 K → ℂ) :=
  phaseHull ((⋃ b ∈ T, weightedSignals e d b) ∪ ({1} ∪ {0}))

def enlarge (d : Grades) (b : Letter) : Letter where
  data := { b.data with degree := Finset.univ.sup (d b) }
  F := b.F
  obs := b.obs

variable {d : Grades}

theorem weighted_subset : weightedWaves e T d ⊆ latticeWaves e (T.image (enlarge d)) := by
  rintro f ⟨c,hc,g,hg,he⟩
  refine ⟨c,hc,g,?_,he⟩
  rcases hg with h|h
  · obtain ⟨b,hb,y,hy,rfl⟩ := Set.mem_iUnion₂.mp h
    exact Or.inl (Set.mem_iUnion₂.mpr
      ⟨enlarge d b,Finset.mem_image_of_mem _ hb,y,hy.uniform,rfl⟩)
  exact Or.inr h

theorem lattice_subset_weighted (hw : ∀ b ∈ T, ∀ i, b.data.degree ≤ d b i) :
    latticeWaves e T ⊆ weightedWaves e T d := by
  rintro f ⟨c,hc,g,hg,he⟩
  refine ⟨c,hc,g,?_,he⟩
  rcases hg with h|h
  · obtain ⟨b,hb,y,hy,rfl⟩ := Set.mem_iUnion₂.mp h
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨b,hb,y,fun i => (hy i).raise (hw b hb i),rfl⟩)
  exact Or.inr h

theorem weighted_source (e : Coordinates K) (hw : ∀ b ∈ T, ∀ i, b.data.degree ≤ d b i) :
    sourceWaves K (signals T) ⊆ weightedWaves e T d :=
  (lattice_source e T).trans (lattice_subset_weighted hw)

theorem weighted_precompose (p : 𝓞 K →+ 𝓞 K) (a : 𝓞 K)
    {f : 𝓞 K → ℂ} (hf : f ∈ weightedWaves e T d) :
    (fun x => f (a+p x)) ∈ weightedWaves e T d := by
  obtain ⟨c,hc,g,hg,he⟩ := hf
  refine ⟨c,hc,fun x => g (a+p x),?_,fun x => he _⟩
  rcases hg with h|h
  · obtain ⟨b,hb,y,hy,rfl⟩ := Set.mem_iUnion₂.mp h
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨b,hb,_,hy.affine p a,rfl⟩)
  · right
    rcases h with (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem weighted_phases : PhaseStable (weightedWaves e T d) := by
  rintro c hc f ⟨z,hz,g,hg,he⟩
  exact ⟨c*z,by rw [norm_mul,hc,hz,one_mul],g,hg,fun x => by simp only [he,mul_assoc]⟩

theorem weighted_stable : AffineStable (weightedWaves e T d) := by
  intro p a f hf
  change (fun x => -f (a+(AddMonoidHom.mulLeft p) x)) ∈ weightedWaves e T d
  simpa only [neg_one_mul] using
    weighted_phases (-1) (by simp) _ (weighted_precompose (AddMonoidHom.mulLeft p) a hf)

theorem weighted_codes (e : Coordinates K) (T : Finset Letter) (d : Grades) :
    ∃ k, CubeCodes e (weightedWaves e T d) k := by
  have h (b : Letter) : ∃ k, CubeCodes e (weightedSignals e d b) k :=
    b.data.chart.codes (Terms.monomials e (Finset.univ.sup (d b))) b.data.nonneg b.obs (by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx.uniform,rfl⟩)
  obtain ⟨k,hk⟩ := CubeCodes.finite_union T (weightedSignals e d) (fun b _ => h b)
  exact ⟨_,(hk.union ((CubeCodes.single e 1).union (CubeCodes.single e 0))).phase⟩

theorem weighted_model (e : Coordinates K) (T : Finset Letter) (d : Grades) :
    CutModel e (weightedWaves e T d) :=
  ⟨weighted_stable,fun f hf => lattice_unit f (weighted_subset hf),
    ⟨1,⟨1,norm_one,1,Or.inr (Or.inl rfl),fun _ => by simp⟩,0,by simp⟩,weighted_codes e T d⟩

end SarnakK.Malcev
