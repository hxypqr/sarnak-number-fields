module

public import SarnakK.MarkWaveLattice
public import SarnakK.RaisingBridgeCutStart

/-!
# Clipped models with genuinely multivariate trajectories

The enlargement from affine integer pullbacks to unrestricted
polynomial coordinate trajectories preserves the finite list of
observables. The chart parameter estimate supplies the required
polynomial covering bound on cubes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {T : Finset Letter}

def latticeSignals (e : Coordinates K) (b : Letter) : Set (𝓞 K → ℂ) :=
  {f | ∃ x : 𝓞 K → Space b.data.dim, LatticeTrajectory e b.data.degree x ∧ f = b.F ∘ x}

def latticeFamily (e : Coordinates K) (T : Finset Letter) : Set (𝓞 K → ℂ) :=
  ⋃ b ∈ T, latticeSignals e b

def latticeWaves (e : Coordinates K) (T : Finset Letter) : Set (𝓞 K → ℂ) :=
  phaseHull (latticeFamily e T ∪ ({1} ∪ {0}))

theorem lattice_source (e : Coordinates K) (T : Finset Letter) :
    sourceWaves K (signals T) ⊆ latticeWaves e T := by
  intro f hf
  obtain ⟨c,hc,g,hg,he⟩ := sourceWaves_subset hf
  refine ⟨c,hc,g,?_,he⟩
  rcases hg with ⟨w,hw,q,z,h⟩|h
  · obtain ⟨b,hb,x,hx,rfl⟩ := Set.mem_iUnion₂.mp hw
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨b,hb,_,hx.lattice e q z,funext h⟩)
  · exact Or.inr h

theorem lattice_unit : ∀ f ∈ latticeWaves e T, ∀ x, ‖f x‖ ≤ 1 := by
  rintro f ⟨c,hc,g,hg,he⟩ x
  rw [he,norm_mul,hc,one_mul]
  rcases hg with h|h
  · obtain ⟨b,_,y,_,rfl⟩ := Set.mem_iUnion₂.mp h
    exact b.obs.unit _
  · rcases h with (rfl|rfl) <;> simp

theorem lattice_precompose (p : 𝓞 K →+ 𝓞 K) (a : 𝓞 K)
    {f : 𝓞 K → ℂ} (hf : f ∈ latticeWaves e T) :
    (fun x => f (a+p x)) ∈ latticeWaves e T := by
  obtain ⟨c,hc,g,hg,he⟩ := hf
  refine ⟨c,hc,fun x => g (a+p x),?_,fun x => he _⟩
  rcases hg with h|h
  · obtain ⟨b,hb,y,hy,rfl⟩ := Set.mem_iUnion₂.mp h
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨b,hb,_,hy.affine p a,rfl⟩)
  · right
    rcases h with (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem lattice_phases : PhaseStable (latticeWaves e T) := by
  rintro c hc f ⟨z,hz,g,hg,he⟩
  exact ⟨c*z,by rw [norm_mul,hc,hz,one_mul],g,hg,fun x => by simp only [he,mul_assoc]⟩

theorem lattice_stable : AffineStable (latticeWaves e T) := by
  intro p a f hf
  change (fun x => -f (a+(AddMonoidHom.mulLeft p) x)) ∈ latticeWaves e T
  simpa only [neg_one_mul] using
    lattice_phases (-1) (by simp) _ (lattice_precompose (AddMonoidHom.mulLeft p) a hf)

theorem lattice_codes (e : Coordinates K) (T : Finset Letter) :
    ∃ k, CubeCodes e (latticeWaves e T) k := by
  have h (b : Letter) : ∃ k, CubeCodes e (latticeSignals e b) k :=
    b.data.chart.codes (Terms.monomials e b.data.degree) b.data.nonneg b.obs (fun _ hf => hf)
  obtain ⟨k,hk⟩ := CubeCodes.finite_union T (latticeSignals e) (fun b _ => h b)
  exact ⟨_,(hk.union ((CubeCodes.single e 1).union (CubeCodes.single e 0))).phase⟩

theorem lattice_model (e : Coordinates K) (T : Finset Letter) : CutModel e (latticeWaves e T) :=
  ⟨lattice_stable,lattice_unit,⟨1,lattice_source e T sourceWaves_one,0,by simp⟩,lattice_codes e T⟩

theorem CofinalInverse.lattice_models (h : CofinalInverse) :
    ∃ L : ℕ → Finset Letter,
      (∀ s : ℕ, 2 ≤ s → IntervalInverse (fun k => signals (L k)) s) ∧
      ∀ (K : Type) [Field K] [NumberField K] (e : Coordinates K) (k : ℕ),
        sourceWaves K (signals (L k)) ⊆ latticeWaves e (L k) ∧
        CutModel e (latticeWaves e (L k)) ∧ PhaseStable (latticeWaves e (L k)) := by
  obtain ⟨T,hT⟩ := h.interval
  exact ⟨T,hT,fun _ _ _ e k => ⟨lattice_source e (T k),lattice_model e (T k),lattice_phases⟩⟩

end SarnakK.Malcev
