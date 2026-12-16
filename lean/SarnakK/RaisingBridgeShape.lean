module

public import SarnakK.RaisingBridgeProfiles

/-!
# Basic calculus of archimedean windows

Multiplication and cancellation of the same prime profile both cost
one annular margin. At level one, the profile is identically one.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


variable {r s : InfinitePlace K → ℝ} {R W W' a X Y : ℝ} {p x : 𝓞 K}

omit [NumberField K] in
theorem ProfileBound.pos (h : ProfileBound r R) (hR : 0 < R) (v : InfinitePlace K) :
    0 < r v := lt_of_lt_of_le (inv_pos.mpr hR) (h v).1

omit [NumberField K] in
theorem ProfileBound.power (h : ProfileBound r 2) {j J : ℕ} (hj : j ≤ J) :
    ProfileBound (r^j) (2^J) := by
  intro v
  rw [Pi.pow_apply]
  have h₁ : (2:ℝ)^j ≤ 2^J := pow_le_pow_right₀ (by norm_num) hj
  constructor
  · refine (inv_anti₀ (by positivity) h₁).trans ?_
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (h v).1 _
  exact (pow_le_pow_left₀ (h.pos (by norm_num) v).le (h v).2 _).trans h₁

omit [NumberField K] in
theorem WithinProfile.widen (h : WithinProfile r W X x) (hW : 0 < W) (hw : W ≤ W') :
    WithinProfile r W' X x := by
  intro φ
  obtain ⟨hl,hu⟩ := h φ
  have h₁ := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hu) hW
  exact ⟨(div_le_div_of_nonneg_left h₁ hW hw).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right hw h₁)⟩

theorem WithinProfile.annulus (h : WithinProfile r W X x) (hr : ProfileBound r R)
    (hW : 0 < W) (hX : 0 ≤ X) : x ∈ annulus K (R*W) X := by
  refine mem_annulus.mpr fun φ => ?_
  obtain ⟨hl,hu⟩ := h φ
  obtain ⟨h₁,h₂⟩ := hr (InfinitePlace.mk φ)
  constructor
  · rw [← div_div,div_eq_inv_mul X R]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hX) hW.le).trans hl
  refine hu.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hX)
    hW.le).trans_eq ?_)
  ring

theorem profile_one : WithinProfile 1 W X x ↔ x ∈ annulus K W X := by
  simp only [WithinProfile,Pi.one_apply,one_mul,mem_annulus,inAnnulus]

omit [NumberField K] in
theorem WithinProfile.mul (hp : WithinProfile r a X p) (hx : WithinProfile s W Y x)
    (hW : 0 < W) :
    WithinProfile (r*s) (a*W) (X*Y) (p*x) := by
  intro φ
  obtain ⟨hl,hu⟩ := hp φ
  obtain ⟨hl',hu'⟩ := hx φ
  have hn := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hu') hW
  simp only [Pi.mul_apply,map_mul,norm_mul]
  rw [mul_mul_mul_comm (r _) (s _) X Y,mul_div_mul_comm,mul_mul_mul_comm a W]
  exact ⟨mul_le_mul hl hl' (div_nonneg hn hW.le) (norm_nonneg _),
    mul_le_mul hu hu' (norm_nonneg _) ((norm_nonneg _).trans hu)⟩

omit [NumberField K] in
theorem WithinProfile.div (hp : WithinProfile r a X p)
    (hx : WithinProfile (r*s) W (X*Y) (p*x))
    (ha : 0 < a) (hr : ∀ v, 0 < r v) (hX : 0 < X) :
    WithinProfile s (a*W) Y x := by
  intro φ
  obtain ⟨hl,hu⟩ := hp φ
  have h := hx φ
  simp only [Pi.mul_apply,map_mul,norm_mul] at h
  rw [mul_mul_mul_comm (r _) (s _) X Y] at h
  let n := r (InfinitePlace.mk φ)*X
  let y := s (InfinitePlace.mk φ)*Y
  have hn : 0 < n := mul_pos (hr _) hX
  constructor
  · refine le_of_mul_le_mul_left ?_ (mul_pos ha hn)
    refine le_trans (le_of_eq ?_) (h.1.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
    change a*n*(y/(a*W))=n*y/W
    rw [mul_div_assoc',mul_assoc,mul_div_mul_left _ _ ha.ne']
  · refine le_of_mul_le_mul_left ?_ (div_pos hn ha)
    refine (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans (h.2.trans (le_of_eq ?_))
    change W*(n*y)=n/a*(a*W*y)
    field_simp

end SarnakK.PrimeTransfer
