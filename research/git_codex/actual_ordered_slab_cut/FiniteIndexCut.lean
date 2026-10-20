import OriginalNativeRelativeIndexOrdering

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOrderedSlabCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeRelativeIndexOrdering
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ} {a b:ℝ}

/-- Actual finite original critical values and genuine native index sorting
supply a strict index2/index3 cut. Anchors a and b handle EMPTY critical
sides without pretending a level is inhabited. -/
theorem exists_native_index_two_three_cut
    (D:OriginalMorseData U g f₀ f₁) (hab:a<b)
    (hsorted:isSelfIndexing nativeModel g a b) :
    ∃t:ℝ,t∈Ioo a b ∧
      (∀x,g x∈Ioo a b→IsCriticalPointAt nativeModel g x→morseIndex nativeModel g x≤2→g x<t) ∧
      (∀x,g x∈Ioo a b→IsCriticalPointAt nativeModel g x→3≤morseIndex nativeModel g x→t<g x) ∧
      ∀x,g x=t→¬IsCriticalPointAt nativeModel g x := by
  classical
  have hS:{x|g x∈Icc a b∧IsCriticalPointAt nativeModel g x}.Finite :=
    D.finite (g ⁻¹' Icc a b) (D.proper.isCompact_preimage isCompact_Icc)
  let C:=hS.toFinset
  let L:Finset ℝ:=insert a ((C.filter fun x=>g x∈Ioo a b∧morseIndex nativeModel g x≤2).image g)
  let H:Finset ℝ:=insert b ((C.filter fun x=>g x∈Ioo a b∧3≤morseIndex nativeModel g x).image g)
  have hL:L.Nonempty:=Finset.insert_nonempty _ _
  have hH:H.Nonempty:=Finset.insert_nonempty _ _
  have hLH:∀l∈L,∀h∈H,l<h := by
    intro l hl h hh
    rcases Finset.mem_insert.mp hl with rfl|hl
    · rcases Finset.mem_insert.mp hh with rfl|hh
      · exact hab
      · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hh
        exact (Finset.mem_filter.mp hx).2.1.1
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hl
      have hxC: x∈C := (Finset.mem_filter.mp hx).1
      have hxData:= (Finset.mem_filter.mp hx).2
      rcases Finset.mem_insert.mp hh with rfl|hh
      · exact hxData.1.2
      · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hh
        have hyC:y∈C := (Finset.mem_filter.mp hy).1
        have hyData:= (Finset.mem_filter.mp hy).2
        exact hsorted x y hxData.1 hyData.1
          (hS.mem_toFinset.mp hxC).2 (hS.mem_toFinset.mp hyC).2 (by omega)
  let l:=L.max' hL
  let h:=H.min' hH
  have hlh:l<h:=hLH l (Finset.max'_mem _ _) h (Finset.min'_mem _ _)
  have hal:a≤l:=Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hhb:h≤b:=Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  let t:ℝ:=(l+h)/2
  have hlt:l<t:=by dsimp [t];linarith
  have hth:t<h:=by dsimp [t];linarith
  have ht:t∈Ioo a b:=⟨hal.trans_lt hlt,hth.trans_le hhb⟩
  have hlow:∀x,g x∈Ioo a b→IsCriticalPointAt nativeModel g x→morseIndex nativeModel g x≤2→g x<t := by
    intro x hx hc hi
    have hxC:x∈C:=hS.mem_toFinset.mpr ⟨Ioo_subset_Icc_self hx,hc⟩
    have hxL:g x∈L:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨x,Finset.mem_filter.mpr ⟨hxC,hx,hi⟩,rfl⟩)
    exact (Finset.le_max' _ _ hxL).trans_lt hlt
  have hhigh:∀x,g x∈Ioo a b→IsCriticalPointAt nativeModel g x→3≤morseIndex nativeModel g x→t<g x := by
    intro x hx hc hi
    have hxC:x∈C:=hS.mem_toFinset.mpr ⟨Ioo_subset_Icc_self hx,hc⟩
    have hxH:g x∈H:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨x,Finset.mem_filter.mpr ⟨hxC,hx,hi⟩,rfl⟩)
    exact hth.trans_le (Finset.min'_le _ _ hxH)
  refine ⟨t,ht,hlow,hhigh,?_⟩
  intro x hxt hc
  have hx:g x∈Ioo a b:=hxt.symm ▸ ht
  rcases le_or_gt (morseIndex nativeModel g x) 2 with hi|hi
  · exact (ne_of_lt (hlow x hx hc hi)) hxt
  · exact (ne_of_lt (hhigh x hx hc (by omega))).symm hxt

end Poincare4D.ActualOrderedSlabCut
