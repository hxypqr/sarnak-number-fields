module

public import SarnakK.TorusMatrix
public import SarnakK.ReachableOrbit

/-!
# Restoring the deleted labels and clearing every positive degree

The temporary maximizing vertices can differ between degrees.
Once all orders are below the rational colours, every edge of the
original graph preserves the order in every degree. We use a single
root and a single product of orders on its reachable component.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open SarnakK.OrbitOrders Matrix
open scoped NumberField BigOperators

variable {K V ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ}

theorem torus_inverts (hA : ColourMatrix A d) {p : 𝓞 K} (hp : Prime (Ideal.span {p}))
    {n : ℕ} (hn : 0 < n) (hlt : n < rationalBelow p) :
    InvertsTorsion n (torusAction (A p)) :=
  adjugate_inverse (hA.det_coprime_order hp (fun h => hlt.not_ge (Nat.le_of_dvd hn h)))
    (torusAction (A p)) (torusAction (A p).adjugate)
    (fun x => (torusAction_adjugate (A p) x).1) (fun x => (torusAction_adjugate (A p) x).2)

theorem restored_order (hA : ColourMatrix A d) {p q : 𝓞 K}
    (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (x y : ι → ℝ) (hx : 0 < addOrderOf (residue x)) (hy : 0 < addOrderOf (residue y))
    (hxq : addOrderOf (residue x) < rationalBelow q)
    (hyp : addOrderOf (residue y) < rationalBelow p)
    (he : ∃ z, applyReal (A q) x - applyReal (A p) y = column z) :
    addOrderOf (residue x) = addOrderOf (residue y) := by
  obtain ⟨z,hz⟩ := he
  have h := torusAction_edge _ _ _ _ z hz
  exact Nat.dvd_antisymm
    (order_dvd_across_edge rfl _ _ (hA.torus_inverts hq hx hxq) h)
    (order_dvd_across_edge rfl _ _ (hA.torus_inverts hp hy hyp) h.symm)

omit [NumberField K] in
theorem remove_central (hA : ColourMatrix A d) (M p q : 𝓞 K)
    (x y u v e : ι → ℝ) (z : ι → ℤ)
    (he : applyReal (A q) x - applyReal (A p) y = column (A M *ᵥ z) + e)
    (hu : applyReal (A q) u - applyReal (A p) v = column z) :
    applyReal (A q) (x - applyReal (A M) u) -
      applyReal (A p) (y - applyReal (A M) v) = e := by
  have h : applyReal (A q) (applyReal (A M) u) - applyReal (A p) (applyReal (A M) v) =
      column (A M *ᵥ z) := by
    rw [← applyReal_mul, ← applyReal_mul, hA.comm q M, hA.comm p M, applyReal_mul,
      applyReal_mul, ← applyReal_sub, hu, applyReal_column]
  rw [applyReal_sub, applyReal_sub, sub_sub_sub_comm, he, h]
  abel

omit [DecidableEq ι] in
theorem corrected_integral (M : Matrix ι ι ℤ) (u : ι → ℝ) (z : ι → ℤ)
    {n : ℕ} (hd : addOrderOf (residue u) ∣ n) :
    IntegralOver (n : ℤ) (applyReal M u - column z) := by
  obtain ⟨w,hw⟩ := (denominator_minimal n u).mpr hd
  refine ⟨M *ᵥ w - (n : ℤ) • z,?_⟩
  rw [smul_sub, ← applyReal_smul, hw, applyReal_column]
  funext i
  simp [column, zsmul_eq_mul]

variable {J : Type} [Fintype J] {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

theorem common_denominator
    (A : ∀ j, 𝓞 K → Matrix (I j) (I j) ℤ) (d : J → ℕ) (hA : ∀ j, ColourMatrix (A j) (d j))
    (E : V → V → 𝓞 K → 𝓞 K → Prop) (S : Finset V) (o : V) (ho : o ∈ S)
    (u : ∀ j, V → I j → ℝ) (b : J → ℕ)
    (hsize : ∀ j, ∀ x ∈ S, 0 < addOrderOf (residue (u j x)) ∧ addOrderOf (residue (u j x)) ≤ b j)
    (hlabels : ∀ x y p q, E x y p q → y ∈ S ∧ Prime (Ideal.span {p}) ∧
      Prime (Ideal.span {q}) ∧ ∀ j, b j < rationalBelow p ∧ b j < rationalBelow q)
    (he : ∀ j x y p q, E x y p q → ∃ z,
      applyReal (A j q) (u j x) - applyReal (A j p) (u j y) = column z)
    (M : 𝓞 K) (z : ∀ j, V → I j → ℤ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ ∏ j, b j ∧
      ∀ x, Relation.ReflTransGen (joins E) o x → x ∈ S ∧
        ∀ j, IntegralOver (n : ℤ) (applyReal (A j M) (u j x) - column (z j x)) := by
  let r (j : J) (x : V) := addOrderOf (residue (u j x))
  have hconst (x : V) (hx : Relation.ReflTransGen (joins E) o x) :
      x ∈ S ∧ ∀ j, r j x = r j o := by
    induction hx with
    | refl => exact ⟨ho,fun _ => rfl⟩
    | tail _ h ih =>
      obtain ⟨p,q,hpq⟩ := h
      obtain ⟨hy,hp,hq,hl⟩ := hlabels _ _ p q hpq
      refine ⟨hy,fun j => ?_⟩
      obtain ⟨hx₁,hx₂⟩ := hsize j _ ih.1
      obtain ⟨hy₁,hy₂⟩ := hsize j _ hy
      have h' := restored_order (hA j) hp hq _ _ hx₁ hy₁
        (lt_of_le_of_lt hx₂ (hl j).2) (lt_of_le_of_lt hy₂ (hl j).1) (he j _ _ p q hpq)
      exact h'.symm.trans (ih.2 j)
  refine ⟨∏ j, r j o,Finset.prod_pos (fun j _ => (hsize j o ho).1),
    Finset.prod_le_prod (fun j _ => (hsize j o ho).2),?_⟩
  intro x hx
  obtain ⟨hs,hr⟩ := hconst x hx
  refine ⟨hs,fun j => corrected_integral _ _ _ ?_⟩
  change r j x ∣ ∏ k, r k o
  rw [hr j]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

end SarnakK.ColourMatrix
