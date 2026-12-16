module

public import SarnakK.MarkWaveComparison
public import SarnakK.RowSignProbe

/-!
# Realizing the witness mixture as one product trajectory

Each witness comes from one member of the fixed list, or a constant.
The base of the product problem is the product of exactly n such
trajectories with the arithmetic mean observable.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {T : Finset Letter} {n N : ℕ}

structure Witness (e : Coordinates K) (T : Finset Letter) where
  tag : Option ↥T
  phase : ℂ
  bounded : ‖phase‖ ≤ 1
  path : 𝓞 K → (Fibre.family e T tag).X
  member : path ∈ (Fibre.family e T tag).paths

namespace Witness

abbrev X (a : Witness e T) := (Fibre.family e T a.tag).X

def read (a : Witness e T) (z : a.X) := a.phase * (Fibre.family e T a.tag).read z

theorem read_bound (a : Witness e T) (z : a.X) : ‖a.read z‖ ≤ 1 := by
  rw [read,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) a.bounded).trans
    ((Fibre.family e T a.tag).bounded z)

theorem realize {f : ↥(cube e N) → ℂ} (hf : f ∈ latticeProbes e T N) :
    ∃ a : Witness e T, ∀ v, f v = a.read (a.path v.val) := by
  obtain ⟨g,hg,he⟩ := hf
  rcases Fibre.family_cases hg with rfl|⟨i,h⟩
  · let a : Witness e T := ⟨none,0,by simp,fun _ => (),Set.mem_univ _⟩
    exact ⟨a,fun v => by simp [he,read,a]⟩
  obtain ⟨z,hz,_,⟨p,hp,rfl⟩,hu⟩ := h
  exact ⟨⟨i,z,hz.le,p,hp⟩,fun v => (he v).trans (hu _)⟩

theorem mean_bound (hn : 0 < n) {z : Fin n → ℂ} {c : ℝ} (h : ∀ i, ‖z i‖ ≤ c) :
    ‖(n:ℝ)⁻¹ • ∑ i, z i‖ ≤ c := by
  have h₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h₀.le),inv_mul_le_iff₀ h₀]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def track (a : Fin n → Witness e T) (hn : 0 < n) (N : ℕ) : Track ↥(cube e N) where
  Y := ∀ i, (a i).X
  atSite v i := (a i).path v.val
  read z := (n:ℝ)⁻¹ • ∑ i, (a i).read (z i)
  bounded z := mean_bound hn (fun i => (a i).read_bound (z i))

theorem tuple (hn : 0 < n) {z : Fin n → ↥(cube e N) → ℂ}
    (hz : ∀ i, z i ∈ latticeProbes e T N) :
    ∃ a : Fin n → Witness e T, ∀ v, (track a hn N).read ((track a hn N).atSite v) =
      ((n:ℝ)⁻¹ • (∑ i, z i)) v := by
  choose a ha using fun i => realize (hz i)
  refine ⟨a,fun v => ?_⟩
  rw [Pi.smul_apply,Finset.sum_apply]
  change (n:ℝ)⁻¹ • ∑ i, (a i).read ((a i).path v.val) = _
  simp only [ha]

end Witness

def ProductComparison (e : Coordinates K) (T U : Finset Letter) (k : ℕ)
    (P : Finset (𝓞 K)) [∀ d, Fintype (PrimeAlphabet P d)] (N : ℕ) (τ ρ a : ℝ) : Prop :=
  ∀ z : Fin (steps τ) → Witness e U, ∀ i : Option ↥T,
    ((Fibre.family e T i).problem k P (Witness.track z (steps_pos τ) N)).comparison ρ
      (allowance T τ a)

theorem ProductComparison.compares {U : Finset Letter} {k : ℕ} {P : Finset (𝓞 K)}
    [∀ d, Fintype (PrimeAlphabet P d)] {τ ρ a : ℝ} (h : ProductComparison e T U k P N τ ρ a) :
    Compares e T k P N (latticeProbes e U N) τ ρ a := by
  intro z hz
  obtain ⟨y,hy⟩ := Witness.tuple (steps_pos τ) (fun i => (hz i).1)
  exact ⟨_,hy,h y⟩

end SarnakK.PrimeTransfer.MarkWave
