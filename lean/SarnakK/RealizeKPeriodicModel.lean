module

public import SarnakK.RealizeKPeriodicShift
public import SarnakK.RealizeKPeriodicQuad

/-!
# Products and translates of periodic test functions

The horizontal frequencies concatenate and the forms subtract under
a product with a conjugate. Translation preserves the frequency data.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative.Lattice

variable {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ}
  {χ : Fin r → AddChar G ℂ} {ρ : ℝ}
variable {s : ℕ} {ψ : Fin s → AddChar G ℂ} {Ω : Form r} {Γ : Form s}
  {L K : ℝ} {f g : G → ℂ} {a b : AddChar G ℂ} {t : G}

def Models (χ : Fin r → AddChar G ℂ) (Ω : Form r) (L : ℝ) (f : G → ℂ) : Prop :=
  (∀ x, ‖f x‖ ≤ 1) ∧ (∀ v w, |Ω v w| ≤ (r:ℝ) * (‖v‖*‖w‖)) ∧
  ∃ a : G → AddChar G ℂ,
    (∀ t u, Torus.phase (Ω (logs χ t) (logs χ u)) = a t u * conj (a u t)) ∧
    ∀ (ρ : ℝ) (t : G), ‖logs χ t‖ ≤ ρ → ∀ j : ℕ, (j:ℝ)*ρ ≤ 1/8 →
      Translates f ((j:ℝ)*(L*ρ)) (j • t) (j • a t)

theorem phase_sub (x y : ℝ) : Torus.phase (x-y) = Torus.phase x * conj (Torus.phase y) := by
  have hz : Torus.phase y * conj (Torus.phase y) = 1 := by
    rw [Complex.mul_conj',Torus.phase_norm]
    norm_num
  calc
    _ = Torus.phase (x-y) * (Torus.phase y * conj (Torus.phase y)) := by rw [hz,mul_one]
    _ = _ := by rw [← mul_assoc,← Torus.phase_add,sub_add_cancel]

theorem sub_apply (a b : AddChar G ℂ) (x : G) : (a-b) x = a x * conj (b x) := by
  rw [sub_eq_add_neg,AddChar.add_apply,← b.map_neg_eq_conj,AddChar.neg_apply]

theorem Translates.slide (h : Translates f L t a) (u : G) :
    Translates (fun x => f (x+u)) L t a := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨a u*z,by rw [norm_mul,AddChar.norm_apply,hz,one_mul],fun x => ?_⟩
  change ‖f (x+t+u) - f (x+u) * a x * (a u*z)‖ ≤ L
  rw [add_right_comm,← mul_assoc,mul_assoc (f (x+u)),← a.map_add_eq_mul]
  exact he _

theorem Translates.sub (h : Translates f L t a) (h' : Translates g K t b)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    Translates (fun x => f x * conj (g x)) (L+K) t (a-b) := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨w,hw,he'⟩ := h'
  refine ⟨z * conj w,by rw [norm_mul,Complex.norm_conj,hz,hw,one_mul],fun x => ?_⟩
  have hb : ‖conj (g x*b x*w)‖ ≤ 1 := by
    rw [Complex.norm_conj,norm_mul,norm_mul,AddChar.norm_apply,hw,mul_one,mul_one]
    exact hg _
  rw [show f x * conj (g x) * (a-b) x * (z * conj w) =
    (f x*a x*z) * conj (g x*b x*w) by rw [sub_apply,map_mul,map_mul]; ring]
  refine (mul_dist (hf (x+t)) hb).trans (add_le_add (he _) ?_)
  rw [← map_sub,Complex.norm_conj]
  exact he' _

theorem Models.slide (h : Models χ Ω L f) (u : G) :
    Models χ Ω L (fun x => f (x+u)) := by
  obtain ⟨hf,hΩ,a,he,ht⟩ := h
  exact ⟨fun x => hf _,hΩ,a,he,fun ρ t h j hj => (ht ρ t h j hj).slide u⟩

theorem fst_norm (v : V (r+s)) : ‖fstLin r s v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm v (Fin.castAdd s i)

theorem snd_norm (v : V (r+s)) : ‖sndLin r s v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm v (Fin.natAdd r i)

theorem fst_logs (χ : Fin r → AddChar G ℂ) (ψ : Fin s → AddChar G ℂ) (t : G) :
    fstLin r s (logs (Fin.append χ ψ) t) = logs χ t := by
  ext i
  change angle (Fin.append χ ψ (Fin.castAdd s i)) t = _
  rw [Fin.append_left]
  rfl

theorem snd_logs (χ : Fin r → AddChar G ℂ) (ψ : Fin s → AddChar G ℂ) (t : G) :
    sndLin r s (logs (Fin.append χ ψ) t) = logs ψ t := by
  ext i
  change angle (Fin.append χ ψ (Fin.natAdd r i)) t = _
  rw [Fin.append_right]
  rfl

theorem Models.sub (h : Models χ Ω L f) (h' : Models ψ Γ K g) :
    Models (Fin.append χ ψ) (minus Ω Γ) (L+K) (fun x => f x * conj (g x)) := by
  obtain ⟨hf,hΩ,a,he,ht⟩ := h
  obtain ⟨hg,hΓ,b,he',ht'⟩ := h'
  refine ⟨fun x => bounded_product (hf _) (hg _),?_,fun t => a t - b t,?_,?_⟩
  · intro v w
    rw [minus_apply,Nat.cast_add,add_mul]
    refine (abs_sub ..).trans (add_le_add ((hΩ _ _).trans ?_) ((hΓ _ _).trans ?_))
    · exact mul_le_mul_of_nonneg_left (mul_le_mul (fst_norm _) (fst_norm _)
        (norm_nonneg _) (norm_nonneg _)) (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (snd_norm _) (snd_norm _)
      (norm_nonneg _) (norm_nonneg _)) (by positivity)
  · intro t u
    simp only [minus_apply,fst_logs,snd_logs,phase_sub,he,he',sub_apply,map_mul,
      starRingEnd_self_apply]
    ring
  intro ρ t h j hj
  have h₁ := (fst_norm _).trans h
  have h₂ := (snd_norm _).trans h
  rw [fst_logs] at h₁
  rw [snd_logs] at h₂
  rw [add_mul,mul_add,smul_sub]
  exact (ht ρ t h₁ j hj).sub (ht' ρ t h₂ j hj) hf hg

end SarnakK.Hecke.CoordinateInverse.Derivative.Periodic
