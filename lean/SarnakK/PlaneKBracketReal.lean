module

public import SarnakK.PlaneKBracketGraph

/-!
# Exact real-valued bracket linearization in a cyclic group

No quotient by integers is necessary when the original relation is
already real-valued. Each nonzero vector admits a scalar phase test.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

theorem real_separates (d : ℕ) : Separates (V d) := by
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  let L : V d →ₗ[ℝ] ℝ := (1/(2*x i)) • LinearMap.proj i
  refine ⟨phase.comp L.toAddMonoidHom,fun h => ?_⟩
  change phase ((1/(2*x i))*x i) = 0 at h
  rw [show 1/(2*x i)*x i = 1/2 by field_simp] at h
  obtain ⟨n,hn⟩ := phase_eq (h.trans (map_zero phase).symm)
  have h₀ : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
  have h₁ : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  omega

theorem lattice_real {Λ : AddSubgroup (V k)} (hΛ : Lattice.LocFinite Λ)
    (f : V k → V d) (h : Lattice.Local f Λ (1/4/8)) :
    ∃ L : V k →ₗ[ℝ] V d, ∀ x ∈ Λ, ‖x‖ ≤ scale k → L x = f x := by
  obtain ⟨P⟩ := hΛ.frame
  let L : V k →ₗ[ℝ] V d := ∑ i, (P.coord i).smulRight (f (P.gen i))
  refine ⟨L,fun x hx hs => ?_⟩
  obtain ⟨m,hm,he,hb⟩ := P.expand _ hx
  have hp : ∑ i, ‖m i • P.gen i‖ ≤ 1/4/8 := hb.trans
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (9:ℝ)^k)).trans_eq (scale_cost k))
  have hh := h.expansion P.mem hp
  rw [← he] at hh
  rw [hh]
  simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,hm,Int.cast_smul_eq_zsmul]

variable [NeZero M] {S : Finset (AddChar (ZMod M) ℂ)} {f : ZMod M → V d}
  {A B : Finset (ZMod M)}

omit [NeZero M] in
theorem local_real (C : Lattice.Chart S k) (hf : Freiman f 6 B)
    (hs : ∀ x ∈ bohr S (1/4), x ∈ quad B) :
    ∃ L : V k →ₗ[ℝ] V d, ∀ x : ZMod M, ‖C.log x‖ ≤ scale k → L (C.log x) = extend f B x := by
  have hl : Lattice.Local (extend f B ∘ C.eval) C.lattice (1/4/8) := by
    intro x hx y hy h₁ h₂ h₃
    simp only [Function.comp_apply]
    rw [C.add x hx y hy]
    apply hf.add (hs _ (C.bounded_eval le_rfl hx h₁)) (hs _ (C.bounded_eval le_rfl hy h₂))
    rw [← C.add x hx y hy]
    exact hs _ (C.bounded_eval le_rfl (C.lattice.add_mem hx hy) h₃)
  obtain ⟨L,hL⟩ := lattice_real C.finite _ hl
  exact ⟨L,fun x hx => (hL _ (C.mem x) hx).trans (congrArg _ (C.proj x))⟩

theorem real_patch (C : Lattice.Chart S k) (hf : Freiman f 6 B)
    (hs : ∀ x ∈ bohr S (1/4), x ∈ quad B) (hn : B.Nonempty) :
    ∃ H ⊆ B, B.card ≤ 2^cellCost k * H.card ∧
      ∃ (l : Fin k → ℤ) (L : V k →ₗ[ℝ] V d) (b : V d),
        ∀ x ∈ H, f x = L (coordinates M l x.valMinAbs) + b := by
  obtain ⟨L,hL⟩ := local_real C hf hs
  obtain ⟨l,hl⟩ := chart_frequencies C
  obtain ⟨X,hX,hx,hd⟩ := coordinate_cluster M l (B.image ZMod.valMinAbs)
  rw [Finset.card_image_of_injective _ ZMod.injective_valMinAbs] at hx
  let H := B.filter fun x => x.valMinAbs ∈ X
  have hh : X ⊆ H.image ZMod.valMinAbs := by
    intro n h
    obtain ⟨x,ht,rfl⟩ := Finset.mem_image.mp (hX h)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht,h⟩)
  have hc := hx.trans (Nat.mul_le_mul_left _
    ((Finset.card_le_card hh).trans Finset.card_image_le))
  have hh' : 0 < H.card := Nat.pos_of_mul_pos_left ((Finset.card_pos.mpr hn).trans_le hc)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hh'
  refine ⟨H,Finset.filter_subset _ _,hc,l,L,f y - L (coordinates M l y.valMinAbs),
    fun x ht => ?_⟩
  obtain ⟨hx',ht'⟩ := Finset.mem_filter.mp ht
  obtain ⟨hy',hy''⟩ := Finset.mem_filter.mp hy
  have hu := hd _ ht' _ hy''
  have he := chart_difference C hl _ _ (hu.trans (scale_small _))
  rw [ZMod.coe_valMinAbs,ZMod.coe_valMinAbs] at he
  have h' := hL (x-y) (by rwa [he])
  rw [he,map_sub,hf.sub hx' hy'] at h'
  exact (sub_eq_iff_eq_add.mp h'.symm).trans (by abel)

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
