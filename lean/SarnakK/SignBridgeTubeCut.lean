module

public import SarnakK.SignBridgeTube
public import SarnakK.HeckeBridgeCutCover

/-!
# A common polynomial bound for all the cut-word lists

The code on a larger cube restricts to every smaller cube, including
those below the prime scale. Quantizing the extra harmonic scalar
costs at most three powers of the prime scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
variable (e : Coordinates K) {H N k : ℕ} {S : Set (𝓞 K → ℂ)}

def insideCube (h : H ≤ N) (x : ↥(cube e H)) : ↥(cube e N) :=
  ⟨x.val,(mem_cube_coords e _ _).mpr fun j => by
    obtain ⟨hl,hu⟩ := (mem_cube_coords e _ _).mp x.property j
    exact ⟨hl,hu.trans_le (Int.ofNat_le.mpr h)⟩⟩

def restrictCube (h : H ≤ N) : (↥(cube e N) → ℂ) →ₗ[ℝ] (↥(cube e H) → ℂ) where
  toFun f := f ∘ insideCube e h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_signed (h : H ≤ N) :
    ∀ f, SignedAtom (cutWords e S k H) f →
      ∃ g, SignedAtom (cutWords e S k N) g ∧ restrictCube e h g = f := by
  have hu (f) (hf : f ∈ cutWords e S k H) :
      ∃ g ∈ cutWords e S k N, restrictCube e h g = f := by
    obtain ⟨u,hu,he⟩ := hf
    exact ⟨fun x => u x.val,⟨u,hu,fun _ => rfl⟩,funext fun x => (he x).symm⟩
  intro f hf
  rcases hf with rfl|hf|hf
  · exact ⟨0,Or.inl rfl,map_zero _⟩
  · obtain ⟨g,hg,he⟩ := hu f hf
    exact ⟨g,Or.inr (Or.inl hg),he⟩
  obtain ⟨g,hg,he⟩ := hu _ hf
  exact ⟨-g,Or.inr (Or.inr (by simpa using hg)),by rw [map_neg,he,neg_neg]⟩

def restrictCover {T : Type} {ρ : ℝ} (h : H ≤ N)
    (D : SignedCover (cutWords e S k N) T ρ) : SignedCover (cutWords e S k H) T ρ where
  word t := restrictCube e h (D.word t)
  cost t := by
    have he : ∀ f ∈ cutWords e S k N, WaveCost (cutWords e S k H) 1 (restrictCube e h f) := by
      rintro f ⟨u,hu,hf⟩
      exact .atom ⟨u,hu,fun x => hf (insideCube e h x)⟩
    simpa using (D.cost t).map (restrictCube e h) zero_le_one he
  cover f hf := by
    obtain ⟨g,hg,rfl⟩ := restrict_signed e h f hf
    obtain ⟨i,hi⟩ := D.cover g hg
    exact ⟨i,fun x => hi (insideCube e h x)⟩

def tubeRadius (P : ℕ) : ℝ := ((P:ℝ)^2)⁻¹

theorem tube_list {j : ℕ} (hc : CubeCodes e S j) (hs : AffineStable S)
    (hu : ∀ g ∈ S, ∀ x, ‖g x‖ ≤ 1) (k : ℕ) :
    ∃ d : ℕ, ∀ᶠ P : ℕ in atTop, ∀ H ≤ P^2,
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (D : J → ↥(cube e H) → ℂ),
        WordNet (tube (cutWords e S k H) (tubeRadius P)) D (wordMesh P) ∧
          (Fintype.card J : ℝ) ≤ (P:ℝ)^d := by
  let g := j + maskDegree dK*k + 1
  have hN : Tendsto (fun P : ℕ => P^2) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  refine ⟨3+2*g,?_⟩
  filter_upwards [hN.eventually (hc.cut hs hu k),eventually_ge_atTop 6] with P h hp H hH
  obtain ⟨T,hT,hn,⟨N⟩⟩ := h
  have hP : 0 < P := by omega
  have hpr : 6 ≤ (P:ℝ) := by exact_mod_cast hp
  have hpp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  have hne : Nonempty T := (N.cover 0 (Or.inl rfl)).nonempty
  let R := restrictCover e hH N
  refine ⟨Fin (P^2+1) × T,inferInstance,inferInstance,tubeCode (P^2) R,?_,?_⟩
  · rw [tubeRadius,← Nat.cast_pow]
    apply tube_net (N:=P^2) (by positivity) R (cutWords_unit hu)
    rw [Nat.cast_pow,wordMesh]
    field_simp
    linarith only [hpr]
  · rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_add,pow_mul]
    refine mul_le_mul ?_ (by exact_mod_cast hn) (by positivity) (by positivity)
    push_cast
    rw [pow_succ (P:ℝ) 2]
    nlinarith only [hpr,mul_le_mul_of_nonneg_left hpr (sq_nonneg (P:ℝ))]

end SarnakK.WeightedDescent.Harmonic
