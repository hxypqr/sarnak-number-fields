module

public import SarnakK.MarkWaveChartModel

/-!
# A prescribed chart entry cost independent of the lattice index
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting
open NumberField Malcev Hecke
open scoped Classical BigOperators

theorem LatticeBound.enlarge {I G : Type} [Group G] {X : G → I → ℝ}
    {Γ : Subgroup G} {m l : ℕ} (h : LatticeBound X Γ m) (hd : m ∣ l) : LatticeBound X Γ l := by
  obtain ⟨a,rfl⟩ := hd
  refine ⟨?_,?_⟩
  · intro x hx i
    obtain ⟨n,hn⟩ := h.denominator x hx i
    exact ⟨(a:ℤ)*n,by rw [Nat.cast_mul,mul_comm (m:ℝ),mul_assoc,hn,Int.cast_mul,Int.cast_natCast]⟩
  intro x hx
  apply h.multiples
  intro i
  obtain ⟨n,hn⟩ := hx i
  exact ⟨(a:ℤ)*n,by rw [hn,Nat.cast_mul,mul_assoc,Int.cast_mul,Int.cast_natCast]⟩

namespace Bundle.Flag

def chartEntry (s b : ℕ) := chartCost s (dilationCost (s+1) b (b.factorial*b.factorial))

theorem chartEntry_tower {s b : ℕ → ℕ} (hs : TowerBound s) (hb : TowerBound b) :
    TowerBound (fun n => chartEntry (s n) (b n)) := by
  have hh := factorial_bound hb
  exact chartCost_tower hs (dilation_tower (hs.add (TowerBound.const 1)) hb (hh.mul hh))

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G]
    {S : Bundle K G B} {d k s b : ℕ} {U : Flag e S d k s}

namespace RationalChart

variable (C : RationalChart U b)

omit [IsIsometricSMul Gᵐᵒᵖ G] in
theorem cleared (h : U.Arithmetic) :
    (C.rescale (Nat.mul_pos (Nat.factorial_pos b) (Nat.factorial_pos b))).Aligned := by
  obtain ⟨m,hm,hm',hΓ⟩ := h.lattice
  exact C.aligned h (Nat.factorial_pos _) (hΓ.enlarge (Nat.dvd_factorial hm' (hm.trans C.large)))

def entry (h : U.Arithmetic) : SubgroupModel U (chartEntry s b) :=
  (C.rescale _).model h (C.cleared h)

theorem path (h : U.Arithmetic) {g : 𝓞 K → G} (hg : g ∈ S.paths)
    (he : ∀ x, g x ∈ C.ι.range) :
    ∃ f ∈ (C.entry h).T.paths, ∀ x, (C.entry h).ι (f x) = g x := by
  choose f hf using (show ∀ x, ∃ y, C.ι y = g x from he)
  refine ⟨f,?_,hf⟩
  change C.ι ∘ f ∈ S.paths
  rw [show C.ι ∘ f = g from funext hf]
  exact hg

end RationalChart
end Bundle.Flag
end SarnakK.PrimeTransfer.MarkWave.Lifting
