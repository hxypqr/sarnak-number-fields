module

public import SarnakK.MonomialMatrix
public import SarnakK.MatrixHeight

/-!
# Simultaneous exact edge comparisons at the terminal level

Every vertex chooses its own two paths. The chosen denominators can
have common factors, and the output matches the integer witness
of each edge even if it was not used in any of the chosen paths.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open Matrix SarnakK.Closure
open scoped NumberField BigOperators

def detCost (n : ℕ) (Y : ℝ) : ℝ := (n.factorial : ℝ) * Y ^ n

def columnCost (n ℓ : ℕ) (Y H : ℝ) : ℝ :=
  ((n : ℝ) * n.factorial * Y ^ n) * (((ℓ + ℓ : ℕ) : ℝ) * H)

variable {K L V ι κ : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsScalarTower ℚ K L]
    [Fintype ι] [DecidableEq ι]

theorem terminal_columns {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ} (hA : ColourMatrix A d)
    {M : 𝓞 K} {P : Finset (𝓞 K)} (S : Finset V)
    (row : V → Finset (𝓞 K × 𝓞 K)) (go : V → (𝓞 K × 𝓞 K) → V)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hinj : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hrow : ∀ x ∈ S, ∀ e ∈ row x, e.1 ∈ P ∧ e.2 ∈ P ∧
      rationalBelow e.1 ≠ rationalBelow e.2 ∧ go x e ∈ S)
    {ℓ : ℕ} {b H : ℝ} (hb : 0 ≤ b)
    (hmin : ∀ x ∈ S, b + 2 * (ℓ : ℝ) * Module.finrank ℚ K * P.card ≤ ((row x).card : ℝ))
    (hbig : (S.card : ℝ) * ((((ℓ * Module.finrank ℚ K) ^ 2) ^ ℓ : ℕ) : ℝ) < b ^ ℓ)
    (a : V → ι → ℝ) (err : V → 𝓞 K × 𝓞 K → ι → ℝ)
    (hedge : ∀ x, ∀ e ∈ row x, AtError A (Int.castRingHom ℝ) M
      (act A (Int.castRingHom ℝ) e.1 (a x) - act A (Int.castRingHom ℝ) e.2 (a (go x e))) (err x e))
    (hB : ∀ t : List (𝓞 K), t.length < ℓ + ℓ → (∀ p ∈ t, p ∈ P) →
      ∀ y, ∀ e ∈ row y, ‖act A (Int.castRingHom ℝ) t.prod (err y e)‖ ≤ H)
    (hd : 0 < d) (hl : 0 < ℓ)
    (u : (ι → L) → κ → L) (hu : Function.Injective u)
    (σ : κ → Fin d → L ≃ₐ[ℚ] L)
    (hs : ∀ a x i, u ((A a).map (Int.castRingHom L) *ᵥ x) i =
      monomialValue (σ i) a * u x i)
    {Y C B : ℝ} (hY : 1 ≤ Y) (hc : 0 ≤ C) (hb' : 0 ≤ B)
    (hh : ∀ R T : List (𝓞 K), R.length = ℓ + ℓ → T.length = ℓ + ℓ →
      (∀ p ∈ R, p ∈ P) → (∀ p ∈ T, p ∈ P) → ∀ i j, |((A R.prod - A T.prod) i j : ℝ)| ≤ Y)
    (hop : ∀ p ∈ P, ∀ x, ‖applyReal (A p) x‖ ≤ B * ‖x‖)
    (hinv : ∀ x, ‖x‖ ≤ C * ‖applyReal (A M) x‖)
    (hsmall : detCost (Fintype.card ι) Y ^ 2 *
      (C * (H + B * columnCost (Fintype.card ι) ℓ Y H +
        B * columnCost (Fintype.card ι) ℓ Y H)) < 1) :
    ∃ (n : V → ℤ) (v w : V → ι → ℝ), (∀ x ∈ S, n x ≠ 0 ∧
        |(n x : ℝ)| ≤ detCost (Fintype.card ι) Y ∧ IntegralOver (n x) (v x) ∧
        a x = applyReal (A M) (v x) + w x ∧ ‖w x‖ ≤ columnCost (Fintype.card ι) ℓ Y H) ∧
      ∀ x ∈ S, ∀ e ∈ row x, ∃ z : ι → ℤ,
        applyReal (A e.1) (v x) - applyReal (A e.2) (v (go x e)) = column z ∧
        applyReal (A e.1) (a x) - applyReal (A e.2) (a (go x e)) =
          column (A M *ᵥ z) + err x e := by
  have hy : 0 ≤ Y := by linarith
  have hex (x : V) (hx : x ∈ S) : ∃ (n : ℤ) (v w : ι → ℝ), n ≠ 0 ∧
      |(n : ℝ)| ≤ detCost (Fintype.card ι) Y ∧ IntegralOver n v ∧
      a x = applyReal (A M) v + w ∧ ‖w‖ ≤ columnCost (Fintype.card ι) ℓ Y H := by
    obtain ⟨R,T,hR,hT,hr,ht,hne,hcl⟩ := closed_relation hA S row go hp hinj hrow hb hmin
      hbig (Int.castRingHom ℝ) a err hedge hB x hx
    have hmat := hh R T hR hT hr ht
    obtain ⟨v,w,hn,hv,hw,hbound⟩ := vertex_decomposition hd hA u hu σ hs M R.prod T.prod
      (a x) (H := ((ℓ + ℓ : ℕ) : ℝ) * H)
      (C := (Fintype.card ι : ℝ) * (Fintype.card ι).factorial * Y ^ Fintype.card ι)
      (by positivity) hne (adjugate_row_bound _ hY hmat) hcl
    exact ⟨_,v,w,hn,det_bound _ hY hmat,hv,hw,hbound⟩
  choose! n v w h using hex
  refine ⟨n,v,w,h,?_⟩
  intro x hx e he
  obtain ⟨hq,hp',_,hy'⟩ := hrow x hx e he
  obtain ⟨hn,hnd,hv,hw,hwb⟩ := h x hx
  obtain ⟨hm,hmd,hu',ht,htb⟩ := h _ hy'
  obtain ⟨z,hz⟩ := hedge x e he
  refine ⟨z,terminal_edge hA M e.2 e.1 _ _ _ _ _ _ _ _ hz hw ht hn hm hv hu' hc hinv ?_,hz⟩
  have he' := hB [] (by change 0 < ℓ + ℓ; omega) (by simp) x e he
  rw [List.prod_nil, act_one hA] at he'
  have h1 := (hop _ hq (w x)).trans (mul_le_mul_of_nonneg_left hwb hb')
  have h2 := (hop _ hp' (w (go x e))).trans (mul_le_mul_of_nonneg_left htb hb')
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add he' h1) h2) hc
  rw [Int.cast_mul, abs_mul]
  apply lt_of_le_of_lt _ hsmall
  rw [sq]
  exact mul_le_mul (mul_le_mul hnd hmd (abs_nonneg _) ((abs_nonneg _).trans hnd))
    h3 (by positivity) (mul_self_nonneg _)

end SarnakK.ColourMatrix
