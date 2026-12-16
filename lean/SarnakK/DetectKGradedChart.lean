module

public import SarnakK.DetectKAnn

/-! # An integral basis with short dual rows on a filtered quotient -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

variable {V W : Submodule ℝ (I → ℝ)} {v k : I → ℤ} {S T' : Finset (I → ℤ)}

def frameSpace (W : Submodule ℝ (I → ℝ)) (S : Finset (I → ℤ)) :=
  W ⊔ Submodule.span ℝ (Short.row '' (S : Set (I → ℤ)))

omit [Fintype I] in
theorem frame_mono (W : Submodule ℝ (I → ℝ)) (hst : S ⊆ T') :
    frameSpace W S ≤ frameSpace W T' :=
  sup_le_sup_left (Submodule.span_mono (Set.image_mono hst)) _

omit [Fintype I] in
theorem frame_mem (W : Submodule ℝ (I → ℝ)) (hv : v ∈ S) :
    Short.row v ∈ frameSpace W S :=
  (le_sup_right : _ ≤ frameSpace W S) (Submodule.subset_span ⟨v,hv,rfl⟩)

omit [Fintype I] in
theorem frame_le (hw : W ≤ V) (hs : ∀ v ∈ S, Short.row v ∈ V) : frameSpace W S ≤ V :=
  sup_le hw (Submodule.span_le.mpr (by rintro _ ⟨v,hv,rfl⟩; exact hs _ hv))

omit [Fintype I] in
theorem frame_short (hw : plane B W) (hs : ∀ v ∈ S, Short.size B v) :
    plane B (frameSpace W S) := by
  refine frame_le (hw.trans (Submodule.span_mono (Set.image_mono fun v h => ?_))) ?_
  · exact ⟨h.1,(le_sup_left : W ≤ frameSpace W S) h.2⟩
  · intro v hv
    exact Submodule.subset_span ⟨v,⟨hs v hv,frame_mem _ hv⟩,rfl⟩

def essential (W : Submodule ℝ (I → ℝ)) (S : Finset (I → ℤ)) :=
  ∀ v ∈ S, Short.row v ∉ frameSpace W (S.erase v)

theorem essential.card (h : essential W S) :
    S.card ≤ Module.finrank ℝ (frameSpace W S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    have he : essential W S := fun u hu hh =>
      h u (Finset.mem_insert_of_mem hu)
        (frame_mono _ (Finset.erase_subset_erase _ (Finset.subset_insert v S)) hh)
    have hlt : frameSpace W S < frameSpace W (insert v S) := by
      refine lt_of_le_not_ge (frame_mono _ (Finset.subset_insert _ _)) ?_
      intro h'
      apply h v (Finset.mem_insert_self _ _)
      rw [Finset.erase_insert hv]
      exact h' (frame_mem _ (Finset.mem_insert_self _ _))
    rw [Finset.card_insert_of_notMem hv]
    exact (ih he).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)

def allRows (I : Type) [Fintype I] (B : ℕ) : Finset (I → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(B:ℤ)) (B:ℤ)

theorem mem_allRows : v ∈ allRows I B ↔ Short.size B v := by
  rw [allRows,Fintype.mem_piFinset]
  simp only [Finset.mem_Icc,Short.size]
  exact forall_congr' (fun i => by omega)

theorem allRows_card (hr : Fintype.card I ≤ r) (B : ℕ) : (allRows I B).card ≤ (2*B+1)^r := by
  rw [allRows,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Int.card_Icc]
  exact (Nat.pow_le_pow_left (by omega : _ ≤ 2*B+1) _).trans (Nat.pow_le_pow_right (by omega) hr)

theorem minimal_frame (hw : W ≤ V) (hv : plane B V) :
    ∃ S, (∀ v ∈ S, Short.size B v) ∧ frameSpace W S = V ∧ essential W S := by
  let R := (allRows I B).filter fun v => Short.row v ∈ V
  let P := R.powerset.filter fun S => frameSpace W S = V
  have hr : R ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),?_⟩
    apply le_antisymm (frame_le hw (fun v h => (Finset.mem_filter.mp h).2))
    refine hv.trans (le_sup_of_le_right (Submodule.span_mono (Set.image_mono ?_)))
    exact fun v h => Finset.mem_filter.mpr ⟨mem_allRows.mpr h.1,h.2⟩
  obtain ⟨S,hs,hmin⟩ := Finset.exists_min_image P Finset.card ⟨R,hr⟩
  obtain ⟨hsub,he⟩ := Finset.mem_filter.mp hs
  replace hsub := Finset.mem_powerset.mp hsub
  refine ⟨S,fun _ h => mem_allRows.mp (Finset.mem_filter.mp (hsub h)).1,he,?_⟩
  intro v hv hh
  refine Nat.not_lt.mpr (hmin (S.erase v) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub),?_⟩))
    (Finset.card_erase_lt_of_mem hv)
  rw [← he]
  refine le_antisymm (frame_mono _ (Finset.erase_subset _ _)) (frame_le le_sup_left ?_)
  intro u hu
  by_cases h : u = v
  · exact h.symm ▸ hh
  exact frame_mem _ (Finset.mem_erase.mpr ⟨h,hu⟩)

structure Chart (V W : Submodule ℝ (I → ℝ)) (B H : ℕ) where
  S : Finset (I → ℤ)
  small : ∀ v ∈ S, Short.size B v
  basis : frameSpace W S = V
  independent : essential W S
  k : S → I → ℤ
  bound : ∀ v, Short.size H (k v)
  ker : ∀ v, frameSpace W (S.erase v.val) ≤ LinearMap.ker (form (k v))
  active : ∀ v, pairing (k v) v.val ≠ 0

theorem chart (hr : Fintype.card I ≤ r) (hb : 2 ≤ B) (hw : W ≤ V) (hv : plane B V)
    (hw' : plane B W) : Nonempty (Chart V W B (dualHeight r B)) := by
  obtain ⟨S,hs,he,hi⟩ := minimal_frame hw hv
  have hh (v : S) := separate hr hb (frame_short hw'
    (fun _ h => hs _ (Finset.mem_of_mem_erase h))) (hi v v.property)
  choose k hk hk' hn using hh
  exact ⟨⟨S,hs,he,hi,k,hk,hk',hn⟩⟩

end SarnakK.PrimeTransfer.MarkWave.OneParameter
