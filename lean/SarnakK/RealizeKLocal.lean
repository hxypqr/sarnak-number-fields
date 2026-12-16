module

public import SarnakK.RealizeKGraphLift
public import SarnakK.PlaneKBohr

/-!
# Locally additive derivative frequencies

A positive-density set of the selected frequencies agrees, on taking
differences, with one frequency map additive on a Bohr neighbourhood.
All estimates are independent of the group exponent and cardinality.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative

variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → ℂ}
  {ψ : G → AddChar G ℂ} {δ : ℝ} {d : ℕ}

def bohr (S : Finset (AddChar G ℂ)) (ρ : ℝ) : Set G :=
  {x | ∀ χ ∈ S, ‖χ x - 1‖ ≤ ρ}

def LocallyAdditive (φ : G → AddChar G ℂ) (U : Set G) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x+y ∈ U → φ (x+y) = φ x + φ y

structure LocalModel (ψ : G → AddChar G ℂ) (A : Set G) (η : ℝ) (B : Finset G)
    (S : Finset (AddChar G ℂ)) (φ : G → AddChar G ℂ) : Prop where
  subset : ∀ x ∈ B, x ∈ A
  many : η * Fintype.card G ≤ (B.card:ℝ)
  rank : (S.card:ℝ) ≤ 8/η^3
  additive : LocallyAdditive φ (bohr S (1/4))
  difference : ∀ x ∈ B, ∀ y ∈ B, φ (x-y) = ψ x - ψ y

theorem local_model {A : Set G} (hδ : 0 < δ) (he : δ ≤ graphEnergy ψ A) :
    ∃ B S φ, LocalModel ψ A (freimanDensity 6 δ) B S φ := by
  obtain ⟨B,hB,hb,hf⟩ := freiman_graph ψ (by decide : 0 < 6) hδ he
  obtain ⟨S,hS,hs⟩ := bogolyubov (freimanDensity_pos _ hδ) hb
  exact ⟨B,S,localFrequency ψ B,hB,hb,hS,
    fun x hx y hy hxy => hf.local_add (hs x hx) (hs y hy) (hs _ hxy),
    fun _ hx _ hy => hf.local_sub hx hy⟩

theorem SpectrumGraph.line {H : Set (Fin (d+1) → G)}
    {Ψ : (Fin (d+1) → G) → AddChar G ℂ}
    (h : SpectrumGraph f δ H Ψ) (hd : 0 < δ)
    (j : Fin (d+1)) (a : Fin d → G) {A : Set G} (ha : 0 < density A)
    (hA : ∀ t ∈ A, insert j a t ∈ H) :
    ∃ B S φ, LocalModel (Ψ ∘ insert j a) A (freimanDensity 6 ((density A * (δ/2))^4)) B S φ :=
  local_model (by positivity) (h.energy j a A hA)

def localDensity (δ : ℝ) := freimanDensity 6 ((δ/2*(δ/2))^4)

theorem localDensity_pos (hd : 0 < δ) : 0 < localDensity δ :=
  freimanDensity_pos _ (by positivity)

theorem local_spectrum (hf : ∀ x, ‖f x‖ ≤ 1) (hd : 0 < δ)
    (hu : δ ≤ gowersPower 2 f) :
    ∃ H ψ B S φ, LocalModel ψ H (localDensity δ) B S φ ∧
      ∀ h ∈ B, δ/2 ≤ ‖coefficient (multiplicativeDiff f h) (ψ h)‖^2 := by
  obtain ⟨H,ψ,hH,hψ,he⟩ := first_spectral_graph hf hd.le hu
  have he' : (δ/2*(δ/2))^4 ≤ graphEnergy ψ H :=
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hH (by positivity)) _).trans (he H (Set.Subset.refl _))
  obtain ⟨B,S,φ,h⟩ := local_model (by positivity) he'
  exact ⟨H,ψ,B,S,φ,h,fun t ht => hψ t (h.subset t ht)⟩

end SarnakK.Hecke.CoordinateInverse.Derivative
