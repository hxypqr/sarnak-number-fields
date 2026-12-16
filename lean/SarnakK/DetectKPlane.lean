module

public import SarnakK.DetectKColumns

/-!
# Transport of a rational subgroup from the generator basis
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M r b : ℕ}

def GeneratorHeight (X : PolynomialSpace e) (s b : ℕ) (H : Subgroup X.G) : Prop :=
  ∃ V, PlaneHeight b V ∧
    Set.range (fun x : ↥H => X.lieCoord s x.val) = X.columns s '' V

def planePrice (s r b : ℕ) := (1 + b + columnPrice s r) * r

theorem planePrice_tower {u v : ℕ → ℕ} (hu : TowerBound u) (hv : TowerBound v) :
    TowerBound (fun n => planePrice s (u n) (v n)) :=
  (((TowerBound.const 1).add hv).add (columnPrice_tower hu)).mul hu

namespace CentralData

variable (A : X.CentralData s M)

include A in
theorem columns_rat (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    {v : X.I → ℝ} (hv : ∀ i, SmallRat (M^b) (v i)) (i : X.I) :
    SmallRat (M^planePrice s r b) (X.columns s v i) := by
  have hM : 0 < M := by omega
  rw [columns_apply]
  refine (SmallRat.sum Finset.univ (fun j =>
    (hv j).mul (A.column_rat hg hr hm i j))).mono ?_
  rw [Finset.card_univ,planePrice,pow_mul,pow_add,pow_add,pow_one,mul_assoc]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hm) _).trans
    (Nat.pow_le_pow_right (by positivity) hr)

include A in
theorem transport_plane (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    {H : Subgroup X.G} (h : X.GeneratorHeight s (M^b) H) :
    PlaneHeight (M^planePrice s r b) (Set.range fun x : ↥H => X.lieCoord s x.val) := by
  obtain ⟨V,⟨S,hV,hS⟩,he⟩ := h
  refine ⟨X.columns s '' S,?_,?_⟩
  · rw [he,hV,← Submodule.map_span]
    rfl
  rintro _ ⟨v,hv,rfl⟩ i
  apply SmallRat.rational
  apply A.columns_rat hg hr hm
  intro j
  obtain ⟨q,hn,hd,hq⟩ := hS v hv j
  rw [hq]
  exact SmallRat.cast hn hd

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
