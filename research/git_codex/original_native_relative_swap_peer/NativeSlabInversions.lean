import OriginalNativeRelativeSwap
import DifferentialGeometry.Topology.Morse.Rearrangement.Swap

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeIndexOrdering
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeRelativeCriticalSwap
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g g':CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ} {a b:ℝ}
private local instance fiveIsManifold:IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _;infer_instance

/-- The reference's pure finite inversion relation, in its actual five
coordinate model on the SAME native W. Critical points and indices are
explicitly transferred from original native data below; no Boundaryless. -/
def slabInversions (g:CappedCylinder (U:Set P)→ℝ) (a b:ℝ) :
    Set (CappedCylinder (U:Set P)×CappedCylinder (U:Set P)) := Swap.invSet fiveModel g a b

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem critical_five_iff_native (g:CappedCylinder (U:Set P)→ℝ) (x:CappedCylinder (U:Set P)) :
    IsCriticalPointAt fiveModel g x↔IsCriticalPointAt nativeModel g x :=
  isCriticalPointAt_transContinuousLinearEquiv_iff nativeModel fiveCoordinates g x

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem slabInversions_finite (D₀:OriginalMorseData U g f₀ f₁) : (slabInversions g a b).Finite := by
  have hC:{x|g x∈Icc a b∧IsCriticalPointAt nativeModel g x}.Finite :=
    D₀.finite (g ⁻¹' Icc a b) (D₀.proper.isCompact_preimage isCompact_Icc)
  refine (hC.prod hC).subset ?_
  intro pq hpq
  exact ⟨⟨Ioo_subset_Icc_self hpq.1.1,(critical_five_iff_native g _).mp hpq.1.2⟩,
    ⟨Ioo_subset_Icc_self hpq.2.1.1,(critical_five_iff_native g _).mp hpq.2.1.2⟩⟩

omit [T2Space P] in
/-- Minimal actual inversion height gap produces adjacent ORIGINAL native
critical points. Finiteness comes from actual proper original data. -/
theorem exists_adjacent_native_inversion (D₀:OriginalMorseData U g f₀ f₁)
    (hne:(slabInversions g a b).Nonempty) :
    ∃p q:CappedCylinder (U:Set P),g p∈Ioo a b∧g q∈Ioo a b∧
      IsCriticalPointAt nativeModel g p∧IsCriticalPointAt nativeModel g q∧
      g p<g q∧morseIndex nativeModel g q<morseIndex nativeModel g p∧
      ∀x,g x∈Ioo a b→IsCriticalPointAt nativeModel g x→g x∉Ioo (g p) (g q) := by
  classical
  have hfin:=slabInversions_finite D₀ (a:=a) (b:=b)
  obtain ⟨⟨p,q⟩,hpq,hmin⟩ := Finset.exists_min_image hfin.toFinset
    (fun pq:CappedCylinder (U:Set P)×CappedCylinder (U:Set P)=>g pq.2-g pq.1)
    (by obtain ⟨pq,hpq⟩:=hne;exact ⟨pq,hfin.mem_toFinset.mpr hpq⟩)
  rw [hfin.mem_toFinset] at hpq
  obtain ⟨⟨hp,hcp5⟩,⟨hq,hcq5⟩,hlt,hidx5⟩:=hpq
  have hcp: IsCriticalPointAt nativeModel g p := (critical_five_iff_native g p).mp hcp5
  have hcq: IsCriticalPointAt nativeModel g q := (critical_five_iff_native g q).mp hcq5
  have hidx:morseIndex nativeModel g q<morseIndex nativeModel g p := by
    simpa only [original_native_five_index_eq D₀ q hcq,original_native_five_index_eq D₀ p hcp] using hidx5
  refine ⟨p,q,hp,hq,hcp,hcq,hlt,hidx,?_⟩
  intro x hx hcx hmem
  have hcx5: IsCriticalPointAt fiveModel g x := (critical_five_iff_native g x).mpr hcx
  by_cases hi:morseIndex fiveModel g x<morseIndex fiveModel g p
  · have hm:(p,x)∈slabInversions g a b := ⟨⟨hp,hcp5⟩,⟨hx,hcx5⟩,hmem.1,hi⟩
    have hh:=hmin (p,x) (hfin.mem_toFinset.mpr hm)
    simp only at hh;linarith [hmem.2]
  · have hm:(x,q)∈slabInversions g a b :=
      ⟨⟨hx,hcx5⟩,⟨hq,hcq5⟩,hmem.2,hidx5.trans_le (not_lt.mp hi)⟩
    have hh:=hmin (x,q) (hfin.mem_toFinset.mpr hm)
    simp only at hh;linarith [hmem.1]

omit [T2Space P] in
/-- The actual native large swap STRICTLY reduces the actual finite
inversion set, using exactly the proved hsep no-new-crossing condition. -/
theorem slabInversions_ssubset_of_native_swap
    (D₀:OriginalMorseData U g f₀ f₁) (D₁:OriginalMorseData U g' f₀ f₁)
    (hinj:InjOn g {x|g x∈Ioo a b∧IsCriticalPointAt nativeModel g x})
    {p q:CappedCylinder (U:Set P)} (hp:g p∈Ioo a b) (hq:g q∈Ioo a b)
    (hcp:IsCriticalPointAt nativeModel g p) (hcq:IsCriticalPointAt nativeModel g q)
    (hlt:g p<g q)
    (hadj:∀x,g x∈Ioo a b→IsCriticalPointAt nativeModel g x→g x∉Ioo (g p) (g q))
    (hidx:morseIndex nativeModel g q<morseIndex nativeModel g p)
    (hmod:ModifiedWithin g a b g')
    (hcritical:∀x,IsCriticalPointAt nativeModel g' x↔IsCriticalPointAt nativeModel g x)
    (hindex:∀x,IsCriticalPointAt nativeModel g x→morseIndex nativeModel g' x=morseIndex nativeModel g x)
    (hgp:g' p=g p) (hgq:g' q<g p)
    (hother:∀x,IsCriticalPointAt nativeModel g x→x≠q→g' x=g x)
    (hsep:∀x,g x∈Ioo a b→IsCriticalPointAt nativeModel g x→g' q<g x→g p≤g x) :
    slabInversions g' a b⊂slabInversions g a b := by
  have hinj5:InjOn g {x|g x∈Ioo a b∧IsCriticalPointAt fiveModel g x} := by
    intro x hx y hy hxy
    exact hinj ⟨hx.1,(critical_five_iff_native g x).mp hx.2⟩
      ⟨hy.1,(critical_five_iff_native g y).mp hy.2⟩ hxy
  have hcrit5:∀x,IsCriticalPointAt fiveModel g' x↔IsCriticalPointAt fiveModel g x := fun x=>
    (critical_five_iff_native g' x).trans ((hcritical x).trans (critical_five_iff_native g x).symm)
  have hindex5:∀x,IsCriticalPointAt fiveModel g x→morseIndex fiveModel g' x=morseIndex fiveModel g x := by
    intro x hx
    have hxn:=(critical_five_iff_native g x).mp hx
    rw [original_native_five_index_eq D₁ x ((hcritical x).mpr hxn),
      original_native_five_index_eq D₀ x hxn,hindex x hxn]
  have hidx5:morseIndex fiveModel g q<morseIndex fiveModel g p := by
    rw [original_native_five_index_eq D₀ q hcq,original_native_five_index_eq D₀ p hcp];exact hidx
  exact Swap.invSet_ssubset_of_swap (I:=fiveModel) hinj5 hp hq
    ((critical_five_iff_native g p).mpr hcp) ((critical_five_iff_native g q).mpr hcq) hlt
    (fun x hx hcx=>hadj x hx ((critical_five_iff_native g x).mp hcx)) hidx5 hmod hcrit5 hindex5 hgp hgq
    (fun x hx=>hother x ((critical_five_iff_native g x).mp hx))
    (fun x hx hcx=>hsep x hx ((critical_five_iff_native g x).mp hcx))

omit [T2Space P] in
/-- Empty actual inversion relation is the genuine native index-order
condition, by the original native/five index correspondence. -/
theorem native_selfIndexing_of_slabInversions_empty (D₀:OriginalMorseData U g f₀ f₁)
    (hinj:InjOn g {x|g x∈Ioo a b∧IsCriticalPointAt nativeModel g x})
    (hzero:slabInversions g a b=∅) : isSelfIndexing nativeModel g a b := by
  intro p q hp hq hcp hcq hidx
  have hinj5:InjOn g {x|g x∈Ioo a b∧IsCriticalPointAt fiveModel g x} := by
    intro x hx y hy hxy
    exact hinj ⟨hx.1,(critical_five_iff_native g x).mp hx.2⟩
      ⟨hy.1,(critical_five_iff_native g y).mp hy.2⟩ hxy
  have hi5:=Swap.isSelfIndexing_of_invSet_eq_empty (I:=fiveModel) hinj5 hzero
  apply hi5 p q hp hq ((critical_five_iff_native g p).mpr hcp) ((critical_five_iff_native g q).mpr hcq)
  rwa [original_native_five_index_eq D₀ p hcp,original_native_five_index_eq D₀ q hcq]

end Poincare4D.NativeRelativeIndexOrdering
