module

public import SarnakK.KaiKStripResidue

/-!
# Exact decomposition into affine residue classes
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "R" => 𝓞 K

variable {I T : Ideal (𝓞 K)} {a : 𝓞 K} {L : ℝ}

local notation "dK" => Module.finrank ℚ K

def stripCell (e : Coordinates K) (N : ℕ) (a b : R) (T : IdlK) (j : ℕ)
    (H : ℝ) (r : R) : Finset R :=
  (centredBox e (H+1)).filter fun t =>
    let m := T.absNorm
    let u := r + (m:R)*t
    u ∈ centredBox e H ∧
    (Ideal.span {(m:R)}).absNorm * j < (Ideal.span {u}).absNorm * m ∧
    quot m (a*r) + a*t ∈ centredBox e N ∧
    quot m (b*r) + b*t ∈ centredBox e N

theorem mem_stripCell {e : Coordinates K} {N j : ℕ} {H : ℝ} {r t b : R}
    (hH : 0 ≤ H) (hm : 0 < T.absNorm) (ha : a ∈ T) (hb : b ∈ T) (hr : r ∈ stripResidues e T) :
    t ∈ stripCell e N a b T j H r ↔
      r + (T.absNorm:R)*t ∈ gramStrip e N a b T j (centredBox e H) := by
  obtain ⟨hr,hv⟩ := Finset.mem_filter.mp hr
  have hf := (valid_add_iff T r t).mpr hv
  rw [gramStrip,Finset.mem_filter,stripCell,Finset.mem_filter,
    quot_distribute t hm ha hv,quot_distribute t hm hb hv]
  exact ⟨fun ⟨_,hu,hn,hx,hy⟩ => ⟨hu,⟨hf,hn⟩,hx,hy⟩,
    fun ⟨hu,⟨_,hn⟩,hx,hy⟩ => ⟨residue_bound hm hH hr hu,hu,hn,hx,hy⟩⟩

theorem strip_split {e : Coordinates K} {N j : ℕ} {H : ℝ} {b : R}
    (hH : 0 ≤ H) (hm : 0 < T.absNorm) (ha : a ∈ T) (hb : b ∈ T)
    (F : R → R → ℂ) :
    (∑ u ∈ gramStrip e N a b T j (centredBox e H),
        F (quot T.absNorm (a*u)) (quot T.absNorm (b*u))) =
      ∑ r ∈ stripResidues e T, ∑ t ∈ stripCell e N a b T j H r,
        F (quot T.absNorm (a*r) + a*t) (quot T.absNorm (b*r) + b*t) := by
  symm
  rw [← Finset.sum_sigma (stripResidues e T) (stripCell e N a b T j H)
    (fun z => F (quot T.absNorm (a*z.1) + a*z.2) (quot T.absNorm (b*z.1) + b*z.2))]
  refine Finset.sum_bij (fun z _ => z.1 + (T.absNorm:R)*z.2) ?_ ?_ ?_ ?_
  · rintro ⟨r,t⟩ h
    obtain ⟨hr,ht⟩ := Finset.mem_sigma.mp h
    exact (mem_stripCell hH hm ha hb hr).mp ht
  · rintro ⟨r,t⟩ h ⟨s,v⟩ h' he
    obtain ⟨hr,_⟩ := Finset.mem_sigma.mp h
    obtain ⟨hs,_⟩ := Finset.mem_sigma.mp h'
    obtain ⟨rfl,rfl⟩ := modular_unique hm (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hs).1 he
    rfl
  · intro u hu
    obtain ⟨r,hr,t,rfl⟩ := modular_decompose e hm u
    have hv := (valid_add_iff T r t).mp (Finset.mem_filter.mp hu).2.1.1
    have hw : r ∈ stripResidues e T := Finset.mem_filter.mpr ⟨hr,hv⟩
    exact ⟨⟨r,t⟩,Finset.mem_sigma.mpr ⟨hw,(mem_stripCell hH hm ha hb hw).mpr hu⟩,rfl⟩
  · rintro ⟨r,t⟩ h
    have hv := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).1).2
    exact congrArg₂ F (quot_distribute t hm ha hv).symm (quot_distribute t hm hb hv).symm

end SarnakK.PrimeClasses.Kai.Vaughan
