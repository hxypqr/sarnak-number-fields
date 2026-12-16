module

public import SarnakK.AnalyticKCoordinate

/-!
# From local Tate parameters to the mixed-space frequencies

The two predicates below match Rogerhu12/hecke-seven-eighths, commit
c77efa9237c4635ed61933fbca98722c359c984a, relative to `src/HeckeGeneral`.

* `Bridge/FLTDuality.lean` 87–101 gives the radial and angular identities.
* `Bridge/FLTInfinityParameters.lean` 31–47 and 211–228 identifies their
  local maps and modulus with the stated expressions for the canonical parameters.
* `Characters/InfiniteComponent.lean` 33–49 defines the map at a single place.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField InfinitePlace.Completion
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def InfinityType.LocalRadial (P : InfinityType K) (χ : HeckeCharacter K) : Prop :=
  ∀ (v : InfinitePlace K) (u : v.Completionˣ), 0 < (extensionEmbedding v u.val).re →
    (extensionEmbedding v u.val).im = 0 →
    (χ (IdeleClassGroup.ofCompletion (𝓞 K) K v u) : ℂ) =
      ((‖u.val‖ ^ v.mult : ℝ) : ℂ) ^ ((P.τ v : ℂ) * Complex.I)

def InfinityType.LocalAngular (P : InfinityType K) (χ : HeckeCharacter K) : Prop :=
  ∀ (v : InfinitePlace K) (u : v.Completionˣ), ‖extensionEmbedding v u.val‖ = 1 →
    (χ (IdeleClassGroup.ofCompletion (𝓞 K) K v u) : ℂ) =
      (extensionEmbedding v u.val) ^ P.m v

variable {P : InfinityType K} {χ : HeckeCharacter K}

theorem InfinityType.LocalRadial.frequency (h : P.LocalRadial χ) (v : InfinitePlace K) :
    HasFrequency χ (InfinityType.radial v) (v.mult * P.τ v) := by
  intro r
  obtain ⟨u,hu,hx⟩ := flow_local (InfinityType.radial v) r v
    (fun w hw => by rw [flowCoordinate_radial,ite_eq_right hw])
  rw [flowCoordinate_radial,ite_eq_left rfl,mul_one,← Complex.ofReal_exp] at hu
  have he : ‖u.val‖ = Real.exp r := by
    rw [← (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _,hu,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [hx]
  apply Circle.ext
  refine (h v u (by rw [hu,Complex.ofReal_re]; exact Real.exp_pos _)
    (by rw [hu,Complex.ofReal_im])).trans ?_
  rw [he,Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos (Real.exp_pos r) v.mult).ne'),
    ← Complex.ofReal_log (by positivity),Real.log_pow,Real.log_exp,Circle.coe_exp]
  push_cast
  congr 1
  ring

theorem InfinityType.LocalAngular.frequency (h : P.LocalAngular χ) (v : InfinitePlace K)
    (hv : v.IsComplex) : HasFrequency χ (InfinityType.rotation v hv) (P.m v) := by
  intro r
  obtain ⟨u,hu,hx⟩ := flow_local (InfinityType.rotation v hv) r v
    (fun w hw => by rw [flowCoordinate_rotation,ite_eq_right hw])
  rw [flowCoordinate_rotation,ite_eq_left rfl] at hu
  rw [hx]
  apply Circle.ext
  refine (h v u (by simp [hu,Complex.norm_exp])).trans ?_
  rw [hu,← Complex.exp_int_mul,Circle.coe_exp]
  push_cast
  congr 1
  ring

theorem InfinityType.Parameters.of_local (hr : P.LocalRadial χ) (ha : P.LocalAngular χ) :
    P.Parameters χ := ⟨hr.frequency,ha.frequency⟩

end SarnakK.Hecke
