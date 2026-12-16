module

public import SarnakK.KaiKEntropy
public import SarnakK.CubeCount

/-!
# Independence of the integral basis in the entropy condition
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped Classical NumberField

variable {K X : Type} [Field K] [NumberField K] [MetricSpace X]
local notation "dK" => Module.finrank ℚ K

/-- The cube in the second basis fits in a translate of a fixed
integer dilate of the cube in the first basis, at every positive scale. -/
theorem cube_translate_basis (e e' : Coordinates K) :
    ∃ m : ℕ, 0 < m ∧ ∀ H : ℕ, 0 < H → ∃ t : 𝓞 K,
      ∀ x ∈ cube e' H, x + t ∈ cube e (m*H) := by
  obtain ⟨C,hC,h⟩ := PrimeClasses.basis_height e e'
  let k := ⌈C⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (zero_lt_one.trans_le hC)
  refine ⟨3*k,by positivity,?_⟩
  intro H hH
  refine ⟨e.symm (fun _ => (↑(k*H):ℤ)),?_⟩
  intro x hx
  have hx' (i) : |(e' x i:ℝ)| ≤ H := by
    have hi := (mem_cube_coords _ _ _).mp hx i
    exact_mod_cast (abs_of_nonneg hi.1).le.trans hi.2.le
  apply (mem_cube_coords e _ _).mpr
  intro i
  have hb : |e x i| ≤ (↑(k*H):ℤ) := by
    exact_mod_cast (h x _ (Nat.cast_nonneg H) hx' i).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg H))
  have hp : 0 < (↑(k*H):ℤ) := by positivity
  rw [map_add,Pi.add_apply,AddEquiv.apply_symm_apply,Nat.mul_assoc,Nat.cast_mul 3 (k*H),Nat.cast_ofNat]
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  omega

theorem ZeroEntropy.changeBasis {e : Coordinates K} {T : 𝓞 K → X → X}
    (h : ZeroEntropy (cube e) T) (hT : IsContinuousAction T) (e' : Coordinates K) :
    ZeroEntropy (cube e') T := by
  obtain ⟨m,hm,ha⟩ := cube_translate_basis e e'
  intro δ d hδ hd
  have ht : Tendsto (fun H : ℕ => m*H) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hm) tendsto_id
  filter_upwards [ht.eventually (h δ (d/(m:ℝ)^dK) hδ (by positivity)),
    eventually_gt_atTop 0] with H hH hp
  obtain ⟨C,hC,hc⟩ := hH
  obtain ⟨t,hsub⟩ := ha H hp
  refine ⟨C.image (T t),(Nat.cast_le.mpr Finset.card_image_le).trans (hC.trans_eq ?_),?_⟩
  · rw [card_cube,card_cube,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,mul_pow]
    congr 1
    field_simp
  intro y
  obtain ⟨z,hz,hz'⟩ := hc (T (-t) y)
  refine ⟨T t z,Finset.mem_image_of_mem _ hz,?_⟩
  intro i hi
  have h₁ := hz' _ (hsub _ hi)
  rwa [← hT.add,add_neg_cancel_right,hT.add] at h₁

/-- The entropy and the Jordan region may be expressed in different
integral bases. The entropy test here uses finite open covers. -/
theorem Theorem11.disjoint_open_cover (h : Theorem11 K)
    (hK : Hecke.Hypothesis K) (e e' : Coordinates K)
    (Ω : Set (Fin dK → ℝ)) (hΩ : Bornology.IsBounded Ω)
    (hbd : volume (frontier Ω) = 0) (w : Weight)
    [CompactSpace X] (T : 𝓞 K → X → X) (hT : IsContinuousAction T)
    (ht : OpenCoverZero (cube e') T) (f : X → ℂ) (hf : Continuous f) :
    Tendsto (fun R => ⨆ x : X, ‖(∑ n ∈ region e Ω R,
      (weight w n : ℂ) * f (T n x)) / ((R ^ dK : ℝ) : ℂ)‖) atTop (𝓝 0) :=
  h hK e Ω hΩ hbd w X T hT (ht.spanning.changeBasis hT e) f hf

end SarnakK
