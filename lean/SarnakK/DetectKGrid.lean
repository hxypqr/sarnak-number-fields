module

public import SarnakK.DetectKClear

/-!
# Transfer a central signal to a full integral lattice

Pass to the cover without averaging over the fibres. The frequency is
multiplied by the scale. The correlation is unchanged.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Lifting Interpolation AddCircle
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M N b L : ℕ}

def ExactGrid (X : PolynomialSpace e) : Prop :=
  ∀ x, x ∈ X.lattice ↔ ∀ i, ∃ z : ℤ, X.coord x i = z

theorem ExactGrid.bound (h : X.ExactGrid) : LatticeBound X.coord X.lattice 1 where
  denominator x hx i := by simpa using (h x).mp hx i
  multiples x hx := (h x).mpr fun i => by simpa using hx i

namespace Clearing

variable (h : Clearing X b)
local notation "T" => b ^ 3

include h in
theorem scale_pos : 0 < T := pow_pos h.pos _

def cover : PolynomialSpace e where
  G := X.G
  I := X.I
  coord := X.coord.trans (rescaleEquiv X.I h.scale_pos)
  degree := X.degree
  lattice := h.grid
  paths := X.paths
  graded f := by
    rw [X.graded]
    exact forall_congr' fun _ => (scale_path h.scale_pos).symm

theorem coord (x : X.G) (i : X.I) : h.cover.coord x i = X.coord x i / (T:ℕ) := rfl

theorem norm (x : X.G) : ‖h.cover.coord x‖ = ‖X.coord x‖ / (T:ℕ) :=
  rescale_norm h.scale_pos _

theorem exact_grid : h.cover.ExactGrid := by
  intro x
  change point X b x ↔ _
  have ht : (0:ℝ) < (T:ℕ) := by exact_mod_cast h.scale_pos
  constructor
  · intro hx i
    obtain ⟨z,hz⟩ := hx i
    exact ⟨z,by rw [h.coord,hz,mul_div_cancel_left₀ _ ht.ne']⟩
  intro hx i
  obtain ⟨z,hz⟩ := hx i
  rw [h.coord] at hz
  exact ⟨z,by rw [← hz,mul_div_cancel₀ _ ht.ne']⟩

def line (A : X.CentralData s M) : CentralLine h.cover.lattice where
  z t := A.Z.z (((T:ℕ):ℝ) * t)
  zero := by rw [mul_zero,A.Z.zero]
  add t u := by rw [mul_add,A.Z.add]
  central t x := A.Z.central _ _
  integral n := by
    apply (h.exact_grid _).mpr
    intro i
    rw [h.coord,A.axis]
    split
    · exact ⟨n,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h.scale_pos.ne')⟩
    exact ⟨0,by simp⟩

def lift (A : X.CentralData s M) (hn : 0 < N) (hc : dilationCost s M T ≤ N) :
    h.cover.CentralData s N where
  positive := A.positive
  bound := A.bound
  law := (A.law.dilate h.scale_pos h.coord).mono le_rfl hc
  lattice := ⟨1,hn,by decide,h.exact_grid.bound⟩
  Z := h.line A
  j := A.j
  axis t i := by
    change h.cover.coord (A.Z.z (((T:ℕ):ℝ) * t)) i = _
    rw [h.coord,A.axis]
    split
    · exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h.scale_pos.ne')
    exact zero_div _

theorem frequency (m : ℤ) (a : ℕ) (t : ℝ) :
    fourier m ((a*t:ℝ) : AddCircle (1:ℝ)) =
      fourier (m*a) (t : AddCircle (1:ℝ)) := by
  rw [fourier_apply,fourier_apply,← nsmul_eq_mul,coe_nsmul,mul_smul,natCast_zsmul]

theorem lift_signal {A : X.CentralData s M} (hn : 0 < N) (hc : dilationCost s M T ≤ N)
    {g : 𝓞 K → X.G} {ψ : X.G → ℂ} {m : ℤ}
    (H : CentralSignal A L g ψ m) :
    CentralSignal (h.lift A hn hc) L g ψ (m*(T:ℕ)) := by
  have ht := h.scale_pos
  have hh : M * T ≤ N := (Nat.mul_le_mul_left M (Nat.le_self_pow (by omega : s+1 ≠ 0) _)).trans hc
  have hm : M ≤ N := (Nat.le_mul_of_pos_right _ ht).trans hh
  refine ⟨H.path,H.initial,mul_ne_zero H.nonzero (by positivity),?_,H.unit,
    fun x z hz => H.lattice x z (h.grid_le hz),?_,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right H.height (Int.natCast_nonneg _)).trans (by exact_mod_cast hh)
  · intro t x
    rw [← frequency]
    exact H.character _ x
  · intro x y
    rw [h.norm,← mul_div_assoc,le_div_iff₀ (by exact_mod_cast ht : (0:ℝ) < (T:ℕ))]
    refine (mul_le_mul_of_nonneg_right (H.lip x y) (Nat.cast_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (norm_nonneg _)
  have hM : (0:ℤ) < M := (abs_pos.mpr H.nonzero).trans_le H.height
  have hle := one_div_le_one_div_of_le (by exact_mod_cast hM : (0:ℝ) < M) (Nat.cast_le.mpr hm)
  rw [one_div,one_div] at hle
  exact hle.trans H.mean

end Clearing
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
