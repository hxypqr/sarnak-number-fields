module

public import SarnakK.MarkWavePrimes
public import SarnakK.MarkWaveMass

/-!
# All individual progressions have the expected size up to constants

Use a smaller translated cube as a source. Each of its sites can be
moved into a prescribed residue by a small shift depending on its
original class. Recording this class makes the map injective.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke OrdinaryLaw Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem lower_section {e : Coordinates K} {P : Finset (𝓞 K)}
    {N l : ℕ} (hl : 3*l ≤ N) (d : ↥P) [Fintype (PrimeAlphabet P d)]
    (s : PrimeAlphabet P d → 𝓞 K) (hs : ∀ r, latticeClass d.val (s r) = r)
    (hb : ∀ r, s r ∈ centredBox e (l:ℝ)) (r : PrimeAlphabet P d) :
    (l:ℝ)^dK ≤ Fintype.card (PrimeAlphabet P d) * size (cubeClasses e P N) d r := by
  let a := e.symm (fun _ => (l:ℤ))
  let q := latticeClass d.val
  let f := fun x : ↥(cube e l) => a+x.val + s (r-q (a+x.val))
  have hv (x : ↥(cube e l)) : f x ∈ cube e N := by
    rw [mem_cube_coords]
    intro i
    obtain ⟨h₁,h₂⟩ := (mem_cube_coords e _ _).mp x.property i
    have he := (mem_centredBox e _ _).mp (hb (r-q (a+x.val))) i
    rw [Nat.floor_natCast] at he
    unfold f
    rw [map_add e,map_add e,Pi.add_apply,Pi.add_apply,
      show e a = _ from e.apply_symm_apply (fun _ => (l:ℤ))]
    dsimp only
    omega
  have hr (x : ↥(cube e l)) : q (f x) = r := by
    unfold f
    rw [map_add,show q (s _) = _ from hs _,add_sub_cancel]
  let T (x : ↥(cube e l)) : PrimeAlphabet P d × Slice (cubeClasses e P N) d r :=
    ⟨q (a+x.val),⟨⟨f x,hv x⟩,hr x⟩⟩
  have hi : Function.Injective T := by
    intro x y h
    have he : q (a+x.val) = q (a+y.val) := congrArg Prod.fst h
    have hxy : f x = f y := congrArg (fun t => t.2.val.val) h
    unfold f at hxy
    rw [he] at hxy
    exact Subtype.ext (add_left_cancel (add_right_cancel hxy))
  have hc := Fintype.card_le_of_injective T hi
  rw [Fintype.card_coe,card_cube,Fintype.card_prod] at hc
  unfold size
  exact_mod_cast hc

theorem lower_rows (e : Coordinates K) :
    ∀ᶠ i : ℕ in atTop, ∀ {A : BallSupply K} {ξ c : ℝ} {P : Finset (𝓞 K)}
      [∀ d, Fintype (PrimeAlphabet P d)], A.Cell i ξ c P →
      ∀ {N : ℕ}, 2^i*(i+1)^7 ≤ N → ∀ (d : ↥P) (r : PrimeAlphabet P d),
        (Fintype.card ↥(cube e N):ℝ) ≤
          8^dK * (Fintype.card (PrimeAlphabet P d) * size (cubeClasses e P N) d r) := by
  obtain ⟨C,hC,h⟩ := multiplier_bound e
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*C)),
    eventually_ge_atTop 4] with i hi hi'
  intro A ξ c P _ H N hN d r
  let l := N / 4
  have h₀ : i ≤ N := Nat.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans hN)
  have h₁ : N ≤ 8*l := by unfold l; omega
  have h₂ : ‖timeMul e d.val‖ ≤ (l:ℝ) := by
    refine (h A _ _ (H.1 d.property)).trans ?_
    have h₃ : (i:ℝ) ≤ (((i+1)^7:ℕ):ℝ) :=
      Nat.cast_le.mpr ((Nat.le_succ i).trans (Nat.le_self_pow (by decide) _))
    have h₄ := (mul_le_mul_of_nonneg_right (hi.trans h₃) (Nat.cast_nonneg (2^i)))
    rw [mul_comm (((i+1)^7:ℕ):ℝ),← Nat.cast_mul] at h₄
    have h₅ : ((2^i*(i+1)^7:ℕ):ℝ) ≤ (8:ℝ)*l := by exact_mod_cast hN.trans h₁
    linarith only [h₄,h₅]
  obtain ⟨s⟩ := short_section e (prime_sign (H.prime _ d.property)).1 rfl
  have hb (z) : s.rep z ∈ centredBox e (l:ℝ) := by
    obtain ⟨x,hx,hx'⟩ := s.small z
    rw [raw_centred e (Nat.cast_nonneg _) _,← hx']
    exact ((timeMul e d.val).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans h₂)
  rw [Fintype.card_coe,card_cube,Nat.cast_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (lower_section (N := N) (by unfold l; omega) d s.rep s.residue hb r) (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h₁) _

end SarnakK.PrimeTransfer.MarkWave
