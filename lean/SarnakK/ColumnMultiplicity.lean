module

public import SarnakK.NormColumns
public import SarnakK.ClosedWalkCount

/-!
# Closing two walks with unequal norms

The pair of column norms represents a reduced positive fraction on
colour-disjoint walks. Use the pair itself as a key. Its fibre is
bounded by counting the possible symbols independently at each step.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] {P : Finset (𝓞 K)}
    {w v : List (𝓞 K × 𝓞 K)}

def normKey (w : List (𝓞 K × 𝓞 K)) : ℕ × ℕ :=
  (columnNorm (w.map Prod.fst),columnNorm (w.map Prod.snd))

omit [NumberField K] in
theorem prime_entries (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hw : columnSafe P w) :
    (∀ p ∈ w.map Prod.fst, Prime (Ideal.span {p})) ∧
    (∀ p ∈ w.map Prod.snd, Prime (Ideal.span {p})) := by
  constructor
  · intro p h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact hp _ (hw.1 e he).1
  · intro p h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact hp _ (hw.1 e he).2

theorem normKey_reduced (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hw : columnSafe P w) :
    Nat.Coprime (normKey w).1 (normKey w).2 := by
  obtain ⟨h₁,h₂⟩ := prime_entries hp hw
  refine column_coprime _ _ h₁ h₂ ?_
  intro p h q hq he
  have hl := colour_in_column (h₁ p h) h rfl h₁
  have hr := colour_in_column (h₂ q hq) hq rfl h₂
  exact Finset.disjoint_left.mp hw.2 hl (he.symm ▸ hr)

theorem normKey_ne (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hw : columnSafe P w)
    (hv : columnSafe P v) (hne : normKey w ≠ normKey v) :
    Ideal.absNorm (Ideal.span {(w.map Prod.fst).prod * (v.map Prod.snd).prod}) ≠
      Ideal.absNorm (Ideal.span {(v.map Prod.fst).prod * (w.map Prod.snd).prod}) := by
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  intro he
  obtain ⟨h₁,h₂⟩ := reduced_columns (normKey_reduced hp hw) (normKey_reduced hp hv) he
  exact hne (Prod.ext h₁ h₂)

theorem normKey_card (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hinj : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    {ℓ : ℕ} (F : Finset (List (𝓞 K × 𝓞 K)))
    (hs : ∀ w ∈ F, w.length = ℓ ∧ columnSafe P w)
    (he : ∀ w ∈ F, ∀ v ∈ F, normKey w = normKey v) :
    F.card ≤ ((ℓ * Module.finrank ℚ K) ^ 2) ^ ℓ := by
  rcases F.eq_empty_or_nonempty with h | ⟨u,hu⟩
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  let X := markedLabels P (labelColours (u.map Prod.fst))
  let Y := markedLabels P (labelColours (u.map Prod.snd))
  obtain ⟨hn,hsu⟩ := hs u hu
  obtain ⟨h₁,h₂⟩ := prime_entries hp hsu
  have hcard (g : 𝓞 K × 𝓞 K → 𝓞 K) :
      (markedLabels P (labelColours (u.map g))).card ≤ ℓ * Module.finrank ℚ K := by
    refine (markedLabels_card _ _ hp hinj).trans (Nat.mul_le_mul_right _ ?_)
    exact (labelColours_card _).trans (by rw [List.length_map, hn])
  have hxy : (X ×ˢ Y).card ≤ (ℓ * Module.finrank ℚ K) ^ 2 := by
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul (hcard Prod.fst) (hcard Prod.snd)
  refine (fixed_length_bound (X ×ˢ Y) F ℓ (fun w hw => (hs w hw).1) ?_).trans
    (Nat.pow_le_pow_left hxy ℓ)
  intro w hw e hmem
  obtain ⟨ha,hb⟩ := (hs w hw).2.1 e hmem
  have heq := he w hw u hu
  have hfst : columnNorm (w.map Prod.fst) = columnNorm (u.map Prod.fst) := congrArg Prod.fst heq
  have hsnd : columnNorm (w.map Prod.snd) = columnNorm (u.map Prod.snd) := congrArg Prod.snd heq
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha,colour_in_column (hp _ ha)
    (List.mem_map.mpr ⟨e,hmem,rfl⟩) hfst h₁⟩,Finset.mem_filter.mpr ⟨hb,colour_in_column (hp _ hb)
      (List.mem_map.mpr ⟨e,hmem,rfl⟩) hsnd h₂⟩⟩

/-- A collision at each starting point. The two products on the closed
walk have distinct absolute norms, with no hypothesis on the residue
degrees of the prime elements. -/
theorem unequal_closed_walk {V : Type} (S : Finset V)
    (row : V → Finset (𝓞 K × 𝓞 K)) (go : V → (𝓞 K × 𝓞 K) → V)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hinj : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hrow : ∀ x ∈ S, ∀ e ∈ row x, e.1 ∈ P ∧ e.2 ∈ P ∧
      rationalBelow e.1 ≠ rationalBelow e.2 ∧ go x e ∈ S)
    {ℓ : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hmin : ∀ x ∈ S, b + 2 * (ℓ : ℝ) * Module.finrank ℚ K * P.card ≤ ((row x).card : ℝ))
    (hbig : (S.card : ℝ) * ((((ℓ * Module.finrank ℚ K) ^ 2) ^ ℓ : ℕ) : ℝ) < b ^ ℓ)
    (x : V) (hx : x ∈ S) :
    ∃ w v, w.length = ℓ ∧ v.length = ℓ ∧ columnSafe P w ∧ columnSafe P v ∧
      walkOK row go x w ∧ walkOK row go x v ∧ walkEnd go x w ∈ S ∧
      walkEnd go x w = walkEnd go x v ∧
      Ideal.absNorm (Ideal.span {(w.map Prod.fst).prod * (v.map Prod.snd).prod}) ≠
        Ideal.absNorm (Ideal.span {(v.map Prod.fst).prod * (w.map Prod.snd).prod}) := by
  obtain ⟨w,v,hw,hv,hs,ht,h₁,h₂,h₃,h₄,h₅⟩ :=
    closed_walk_collision P S row go hp hinj hrow hb hmin x hx normKey
      (normKey_card hp hinj) hbig
  exact ⟨w,v,hw,hv,hs,ht,h₁,h₂,h₃,h₄,normKey_ne hp hs ht h₅⟩

end SarnakK.Overlap
