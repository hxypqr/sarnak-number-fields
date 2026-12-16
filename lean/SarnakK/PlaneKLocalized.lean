module

public import SarnakK.PlaneKLocalFrequency
public import SarnakK.PlaneKBohrMass
public import SarnakK.PlaneKHeisLocal
public import SarnakK.RealizeKLatticeQuadratic

/-!
# Fourier extraction for a chart-localized quadratic

We average the derivative correlation over two independent shifts
in a narrow Bohr set. The tent and the polarization each cost at
most one quarter of the correlation on this rectangle. Parseval
recovers one copy of the density of the narrow set.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {S : Finset (AddChar G ℂ)} {r : ℕ}
  {B : Finset G} {f g α : G → ℂ} {φ ψ : G → AddChar G ℂ} {δ η τ σ : ℝ}

omit [Fintype G] in
theorem Lattice.Chart.log_add_of_small (C : Lattice.Chart S r) {x y : G}
    (hx : ‖C.log x‖ ≤ τ) (hy : ‖C.log y‖ ≤ τ) (ht : τ ≤ 1/64) :
    C.log (x+y) = C.log x + C.log y := by
  have h := C.back _ (C.lattice.add_mem (C.mem x) (C.mem y))
    ((norm_add_le ..).trans (by linarith))
  rwa [C.add _ (C.mem x) _ (C.mem y),C.proj,C.proj] at h

theorem tent_close {v : Fin r → ℝ} (hs : 0 < σ) (hv : ‖v‖ ≤ σ*δ) :
    ‖tent σ v - 1‖ ≤ δ := by
  have h := tent_lip hs v 0
  rw [sub_zero,show tent σ (0 : Fin r → ℝ) = 1 by simp [tent]] at h
  exact h.trans (by rw [← div_eq_inv_mul,div_le_iff₀ hs,mul_comm]; exact hv)

theorem localized_frequency (C : Lattice.Chart S r) (Q : Lattice.Form r)
    (h : LocallyAdditive φ (bohr S (1/4)))
    (he : ∀ x ∈ B, ∀ y ∈ B, φ (x-y) = ψ x - ψ y)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hd : 0 < δ) (hη : 0 < η)
    (hb : η * Fintype.card G ≤ (B.card:ℝ))
    (hc : ∀ t ∈ B, δ ≤ ‖coefficient (multiplicativeDiff f t) (ψ t)‖^2)
    (ht : 0 < τ) (ht' : τ ≤ 1/64) (hs : 0 < σ) (hts : 2*τ ≤ σ*(η*δ/4))
    (hp : ∀ x y, ‖C.log x‖ ≤ τ → ‖C.log y‖ ≤ τ →
      ‖Torus.phase (Q (C.log x+C.log y) (C.log x+C.log y) -
        Q (C.log x) (C.log x) - Q (C.log y) (C.log y)) - φ x y‖ ≤ η*δ/4) :
    ∃ (y : G) (χ : AddChar G ℂ), (τ/100)^(2*r)*(η*δ/2) ≤
      ‖coefficient (fun z => f (y+z)*Torus.phase (Q (C.log z) (C.log z))*tent σ (C.log z)) χ‖ := by
  obtain ⟨T,hr,hT⟩ := C.narrow
  let A := bohr T τ
  have hn (u : G) (hu : u ∈ A) := hT τ ht.le u hu
  have hm : (τ/100)^(2*r) ≤ density A :=
    (pow_le_pow_of_le_one (by positivity) (by linarith) (Nat.mul_le_mul_left 2 hr)).trans
      (bohr_mass T ht (by linarith))
  have hsmall (u : G) (hu : u ∈ A) : u ∈ bohr S (1/8) := by
    have h' := C.bounded_eval (ρ := 1/8) (by norm_num) (C.mem u) ((hn u hu).trans (by linarith))
    rwa [C.proj] at h'
  have h₁ : A ⊆ bohr S (1/4) := fun u hu => bohr_mono (by norm_num) (hsmall u hu)
  have h₂ : ∀ u ∈ A, ∀ v ∈ A, u-v ∈ bohr S (1/4) :=
    fun u hu v hv => bohr_mono (by norm_num) (bohr_sub (hsmall u hu) (hsmall v hv))
  obtain ⟨α,ha,hb',hmean⟩ := spectrum_weight hf hd hb hc
  let q (z : G) := Q (C.log z) (C.log z)
  have hq (u : G) (hu : u ∈ A) (v : G) (hv : v ∈ A) :
      ‖Torus.phase (q (u+v) - q u - q v) - φ u v‖ ≤ η*δ/4 := by
    unfold q
    rw [C.log_add_of_small (hn _ hu) (hn _ hv) ht']
    exact hp _ _ (hn _ hu) (hn _ hv)
  have hw (u : G) (hu : u ∈ A) (v : G) (hv : v ∈ A) :
      ‖tent σ (C.log (u+v)) - 1‖ ≤ η*δ/4 := by
    rw [C.log_add_of_small (hn _ hu) (hn _ hv) ht']
    refine tent_close hs ((norm_add_le ..).trans ?_)
    linarith [hn u hu,hn v hv]
  obtain ⟨y,χ,hχ⟩ := local_convolution_frequency (t := fun z => tent σ (C.log z))
    h (fun x hx y hy => he x (hb' _ hx) y (hb' _ hy)) h₁ h₂ ha
    (g := fun x => conj (f x)) (fun x => by rw [Complex.norm_conj]; exact hf x)
    hf (by positivity) hmean (lt_of_lt_of_le (by positivity) hm) hq hw
  exact ⟨y,χ,(mul_le_mul_of_nonneg_right hm (by positivity)).trans hχ⟩

end SarnakK.Hecke.CoordinateInverse.Derivative
