module

public import SarnakK.HeckeBridgePieceCover

/-!
# Finite-dimensional parameter estimates give internal wave nets

A representative is selected only for an occupied cell. In particular,
the mesh on the compact parameter set need not give valid words itself.
The parameter can depend on the cube side.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {e : Coordinates K} {S T : Set (𝓞 K → ℂ)} {k l : ℕ}

theorem CubeCodes.of_names (hn : ∀ᶠ h : ℕ in atTop, ∃ (J : Type) (_ : Fintype J),
    Fintype.card J ≤ h^k ∧ ∃ n : AdmissibleTests S → J, ∀ u v, n u = n v →
      ∀ x ∈ cube e h, ‖u.val x - v.val x‖ ≤ (h : ℝ)⁻¹) :
    CubeCodes e S k := by
  filter_upwards [hn] with h hh
  obtain ⟨J,hJ,hcard,n,hn⟩ := hh
  let _ := hJ
  let w (i : Set.range n) := Classical.choose i.property
  refine ⟨↥(Set.range n),inferInstance,(Fintype.card_subtype_le _).trans hcard,w,?_⟩
  intro u
  let i := Set.rangeFactorization n u
  exact ⟨i,hn u (w i) (Classical.choose_spec i.property).symm⟩

theorem CubeCodes.finer (hc : CubeCodes e S k) (hl : l ≠ 0) :
    ∀ᶠ h : ℕ in atTop, ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ h^(l*k) ∧
      ∃ w : J → AdmissibleTests S, ∀ u : AdmissibleTests S, ∃ j,
        ∀ x ∈ cube e h, ‖u.val x - (w j).val x‖ ≤ ((h : ℝ)^l)⁻¹ := by
  filter_upwards [(tendsto_pow_atTop hl).eventually hc] with h hh
  obtain ⟨J,hJ,hcard,w,hw⟩ := hh
  refine ⟨J,hJ,by rwa [pow_mul],w,?_⟩
  intro u
  obtain ⟨j,hj⟩ := hw u
  refine ⟨j,fun x hx => ?_⟩
  rw [← Nat.cast_pow]
  apply hj
  rw [mem_cube_coords] at hx ⊢
  exact fun i => ⟨(hx i).1,(hx i).2.trans_le (Int.ofNat_le.mpr (Nat.le_self_pow hl h))⟩

theorem twice_mesh {h : ℕ} (hh : 2 ≤ h) :
    ((h : ℝ)^2)⁻¹ + ((h : ℝ)^2)⁻¹ ≤ (h : ℝ)⁻¹ := by
  have hh' : 2 ≤ (h : ℝ) := by exact_mod_cast hh
  have hp : 0 < (h : ℝ) := by linarith
  field_simp
  linarith

theorem CubeCodes.subset (hc : CubeCodes e T k) (hs : S ⊆ T) :
    CubeCodes e S (2*k) := by
  apply CubeCodes.of_names
  filter_upwards [hc.finer (show 2 ≠ (0 : ℕ) by decide),eventually_ge_atTop 2] with h hh h₂
  obtain ⟨J,hJ,hcard,w,hw⟩ := hh
  let incl (u : AdmissibleTests S) : AdmissibleTests T := ⟨_,hs u.property.1,u.property.2⟩
  choose n hn using fun u => hw (incl u)
  refine ⟨J,hJ,hcard,n,?_⟩
  intro u v huv x hx
  have h₁ : ‖u.val x-(w (n u)).val x‖ ≤ _ := hn u x hx
  rw [huv] at h₁
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((w (n v)).val x) _).trans
    ((add_le_add h₁ (by rw [norm_sub_rev]; exact hn v x hx)).trans (twice_mesh h₂))

theorem CubeCodes.enlarge (hc : CubeCodes e S k) (hkl : k ≤ l) : CubeCodes e S l := by
  filter_upwards [hc,eventually_ge_atTop 1] with h hh h₁
  obtain ⟨J,hJ,hcard,w,hw⟩ := hh
  exact ⟨J,hJ,hcard.trans (pow_le_pow_right₀ h₁ hkl),w,hw⟩

theorem CubeCodes.empty (e : Coordinates K) : CubeCodes e ∅ 0 := by
  apply CubeCodes.of_names
  filter_upwards with h
  exact ⟨Unit,inferInstance,by simp,fun _ => (),fun u => False.elim u.property.1⟩

theorem CubeCodes.union (hs : CubeCodes e S k) (ht : CubeCodes e T l) :
    CubeCodes e (S ∪ T) (max k l + 1) := by
  filter_upwards [hs.enlarge (le_max_left k l),ht.enlarge (le_max_right k l),
    eventually_ge_atTop 2] with h hs ht h₂
  obtain ⟨I,hI,hi,u,hu⟩ := hs
  obtain ⟨J,hJ,hj,v,hv⟩ := ht
  let _ := hI
  let _ := hJ
  let w : I ⊕ J → AdmissibleTests (S ∪ T)
    | .inl i => ⟨_,Or.inl (u i).property.1,(u i).property.2⟩
    | .inr j => ⟨_,Or.inr (v j).property.1,(v j).property.2⟩
  refine ⟨I ⊕ J,inferInstance,?_,w,?_⟩
  · rw [Fintype.card_sum,pow_succ]
    exact (Nat.add_le_add hi hj).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ h₂)
  intro z
  rcases z.property.1 with h | h
  · obtain ⟨i,hi⟩ := hu ⟨_,h,z.property.2⟩
    exact ⟨.inl i,hi⟩
  obtain ⟨j,hj⟩ := hv ⟨_,h,z.property.2⟩
  exact ⟨.inr j,hj⟩

theorem CubeCodes.finite_union {ι : Type} (s : Finset ι) (A : ι → Set (𝓞 K → ℂ))
    (hc : ∀ i ∈ s, ∃ k, CubeCodes e (A i) k) :
    ∃ k, CubeCodes e (⋃ i ∈ s, A i) k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simpa using CubeCodes.empty e⟩
  | @insert i s hi ih =>
    obtain ⟨k,hk⟩ := hc i (Finset.mem_insert_self _ _)
    obtain ⟨l,hl⟩ := ih fun j hj => hc j (Finset.mem_insert_of_mem hj)
    exact ⟨_,by simpa only [Finset.set_biUnion_insert] using hk.union hl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A fixed compact chart with polynomial modulus. Neither injectivity nor
a continuous choice of chart representatives is needed. -/
theorem CubeCodes.of_compact {A : Set E} (hA : IsCompact A)
    {C : ℝ} (hC : 0 ≤ C) (l : ℕ)
    (ha : ∀ᶠ h : ℕ in atTop, ∃ a : AdmissibleTests S → E, (∀ u, a u ∈ A) ∧
      ∀ u v, ∀ x ∈ cube e h,
        ‖u.val x - v.val x‖ ≤ C*(h:ℝ)^l * dist (a u) (a v)) :
    CubeCodes e S (1+(l+2)*Module.finrank ℝ E) := by
  obtain ⟨D,hD,hnet⟩ := Hecke.compact_net hA
  apply CubeCodes.of_names
  filter_upwards [ha,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*C)),
    eventually_ge_atTop 1] with h ha hd hc hh
  obtain ⟨a,hm,hclose⟩ := ha
  have h₁ : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hp := zero_lt_one.trans_le h₁
  let r := ((h : ℝ)^(l+2))⁻¹
  obtain ⟨t,_,ht,ht'⟩ := hnet r (by unfold r; positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ h₁))
  choose name hname hmesh using fun u => ht' (a u) (hm u)
  refine ⟨↥t,inferInstance,?_,fun u => ⟨name u,hname u⟩,?_⟩
  · unfold r at ht
    rw [inv_inv] at ht
    have h' := ht.trans (mul_le_mul_of_nonneg_right hd (by positivity))
    rw [Fintype.card_coe,pow_add,pow_one,pow_mul]
    exact_mod_cast h'
  intro u v huv x hx
  have he : name u = name v := congrArg Subtype.val huv
  have hb := hmesh u
  rw [he] at hb
  have hu := (dist_triangle_right _ _ (name v)).trans (add_le_add hb (hmesh v))
  refine (hclose u v x hx).trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_)
  unfold r
  rw [pow_add]
  field_simp
  linarith

end SarnakK.PrimeTransfer
