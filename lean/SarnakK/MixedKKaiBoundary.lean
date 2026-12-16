module

public import SarnakK.MixedKKaiCells

/-!
# A relative boundary estimate uniform in center and modulus
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


variable {d : ℕ}
local notation "E" => (Axis d m → ℝ)

def loss (d m : ℕ) : ℝ :=
  ((m:ℝ)+1) * (d*(m+1):ℕ) * (2:ℝ)^(d*(m+1)-1)

theorem loss_nonneg (d m : ℕ) : 0 ≤ loss d m := by unfold loss; positivity

theorem nearby_power {q r x : ℝ} (hq : 0 < q) (hr : q*(m+1) < r)
    (h : |x-r| ≤ q*(m+1)) (D : ℕ) :
    |x^D-r^D| ≤ r^D * (((m:ℝ)+1)*D*2^(D-1)*q/r) := by
  have hr₀ := (show 0 < q*(m+1) by positivity).trans hr
  have hx : max |x| |r| ≤ 2*r := by
    rw [abs_of_pos hr₀,max_le_iff,abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  cases D with
  | zero => simp
  | succ D =>
    refine (abs_pow_sub_pow_le ..).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_right h (by positivity))
        (pow_le_pow_left₀ (by positivity) hx _)
        (by positivity) (by positivity)).trans ?_)
    rw [Nat.add_sub_cancel,pow_succ r,mul_pow]
    field_simp
    exact le_of_eq (by ring)

theorem lattice_error {X : Type} (e : X ≃ (Axis d m → ℤ)) (D : Finset X)
    (b : E) {q r : ℝ} (hq : 0 < q) (hr : q*(m+1) < r)
    (hD : ∀ z, z ∈ D ↔ (fun j => (e z j : ℝ)) ∈ affineBody b q r) :
    |(D.card:ℝ) - volume.real (affineBody b q r)| ≤
        volume.real (affineBody b q r) * (loss d m * q / r) := by
  obtain ⟨hlo,hhi⟩ := lattice_sandwich e D b hq hr hD
  have hq' : 0 < q*(m+1) := by positivity
  have hr₀ := hq'.trans hr
  rw [affineBody_volume b hq (sub_pos.mpr hr)] at hlo
  rw [affineBody_volume b hq (by positivity)] at hhi
  rw [affineBody_volume b hq hr₀]
  let V := volume.real (cubeBody d m) / q^(d*(m+1))
  have hV : 0 ≤ V := div_nonneg measureReal_nonneg (by positivity)
  have h (x : ℝ) (hx : |x-r| ≤ q*(m+1)) :
      |V*x^(d*(m+1))-V*r^(d*(m+1))| ≤
        V*r^(d*(m+1))*(loss d m * q / r) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hV,mul_assoc V]
    exact mul_le_mul_of_nonneg_left (nearby_power hq hr hx _) hV
  have hl := (abs_le.mp (h (r-q*(m+1)) (by rw [sub_right_comm,sub_self,zero_sub,
    abs_neg,abs_of_pos hq']))).1
  have hu := (abs_le.mp (h (r+q*(m+1)) (by rw [add_sub_cancel_left,abs_of_pos hq']))).2
  unfold V at hl hu
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable (e : Coordinates K) (b y : CubeSpace (𝓞 K) m)

theorem mem_shifted {N : ℕ} (hN : 0 < N) (M : ℕ) (z : CubeSpace (𝓞 K) m) :
    y + (M:𝓞 K) • z ∈ latticeDomain K (centredBox e N) w b ↔
      realParameters e z ∈ affineBody (realParameters e (b + (classModulus w:𝓞 K) • y))
        ((classModulus w:ℝ) * M) N := by
  rw [← mem_classBody e w b _ _ (by simpa using hN),classBody,Nat.floor_natCast,
    realParameters_affine,realParameters_affine]
  simp only [affineBody,Set.mem_preimage,smul_add,mul_smul,add_assoc]

theorem shifted_error {N M : ℕ} (hM : 0 < M)
    (hN : (classModulus w:ℝ)*M*(m+1) < N)
    (D : Finset (CubeSpace (𝓞 K) m))
    (hD : ∀ z, z ∈ D ↔ y + (M:𝓞 K) • z ∈ latticeDomain K (centredBox e N) w b) :
    |(D.card:ℝ) - volume.real (classBody e w b N)/(M:ℝ)^(dK*(m+1))| ≤
      volume.real (classBody e w b N)/(M:ℝ)^(dK*(m+1)) *
        (loss dK m * ((classModulus w:ℝ)*M) / N) := by
  have hq : 0 < (classModulus w:ℝ) := by exact_mod_cast classModulus_pos w
  have hr := (show 0 < (classModulus w:ℝ)*M*(m+1) by positivity).trans hN
  have he := lattice_error (flatten e m) D
    (realParameters e (b + (classModulus w:𝓞 K) • y))
    (by positivity) hN (fun z => (hD z).trans (mem_shifted e b y (Nat.cast_pos.mp hr) M z))
  rw [affineBody_volume _ (by positivity) hr] at he
  rw [classBody,Nat.floor_natCast,affineBody_volume _ hq hr,
    show volume.real (cubeBody dK m) / (classModulus w:ℝ)^(dK*(m+1)) * (N:ℝ)^(dK*(m+1)) /
      (M:ℝ)^(dK*(m+1)) = volume.real (cubeBody dK m) /
        ((classModulus w:ℝ)*M)^(dK*(m+1)) * (N:ℝ)^(dK*(m+1)) by rw [mul_pow]; ring]
  exact he

end SarnakK.PrimeClasses.Kai
