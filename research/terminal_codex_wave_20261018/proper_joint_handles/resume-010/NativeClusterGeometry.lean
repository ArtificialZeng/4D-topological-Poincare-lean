import ActualClusterScales
import CappedComparisonFamilyField

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeFiniteCluster
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeCriticalAttachment NativeComparisonTransport ProperCobordism ProperJointHandles ProperMorseHandleCharts
open BoundaryCompatibleSeed

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
namespace ClusterScales
variable (C : ClusterScales U F c)

def region : Set (CappedCylinder (U:Set P)) :=
  ⋃i,roundingRegion (roundingChart (clusterChart U F c i)) (C.q i)

def rounded : CappedCylinder (U:Set P)→ℝ :=
  let := clusterFintype U F c
  aggregateRounded (fun i=>roundingChart (clusterChart U F c i)) C.q (C.b/4)

def family (s : ℝ) (x : CappedCylinder (U:Set P)) : ℝ :=
  (1-s)*(C.rounded x-c)+s*(g x-c-C.b/4)

theorem family_eq (s : ℝ) (x : CappedCylinder (U:Set P)) :
    let := clusterFintype U F c
    C.family s x=aggregateComparison (fun i=>roundingChart (clusterChart U F c i)) C.q (C.b/4) s x := rfl

theorem rounded_outside {x : CappedCylinder (U:Set P)} (hx : x∉C.region) :
    C.rounded x=g x+C.b/4 := by
  let := clusterFintype U F c
  exact aggregateRounded_outside _ C.q (C.b/4) hx

theorem family_outside {x : CappedCylinder (U:Set P)} (hx : x∉C.region) (s : ℝ) :
    C.family s x=g x-c+C.b/4*(1-2*s) := by
  unfold family
  rw [C.rounded_outside hx]
  ring

theorem region_protected : Disjoint C.region (protectedEnds U F) := by
  rw [region,disjoint_iUnion_left]
  intro i
  exact (clusterChart_protected U F c i).mono_left (roundingRegion_subset_target _ _)

theorem width : C.b/4+2*(C.b/200)≤C.a := by linarith [C.b_le,C.b_pos]

variable [T2Space P]

omit [T2Space P] in
theorem compact_region : IsCompact C.region := by
  let := clusterFintype U F c
  exact isCompact_iUnion (fun i=>isCompact_roundingRegion _ (C.q i))

theorem smooth_rounded (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ C.rounded := by
  let := clusterFintype U F c
  apply (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (I:=nativeModel) fiveCoordinates).mp
  exact contMDiff_aggregateRounded _ C.q (C.b/4)
    ((ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=nativeModel) fiveCoordinates).mpr hg)

theorem smooth_family (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun z : CappedCylinder (U:Set P)×ℝ=>C.family z.2 z.1) := by
  have hr := (C.smooth_rounded hg).comp
    (contMDiff_fst (N:=ℝ) (I:=nativeModel) (J:=𝓘(ℝ,ℝ)))
  have hg' := hg.comp (contMDiff_fst (N:=ℝ) (I:=nativeModel) (J:=𝓘(ℝ,ℝ)))
  have hs := contMDiff_snd (M:=CappedCylinder (U:Set P)) (N:=ℝ)
    (I:=nativeModel) (J:=𝓘(ℝ,ℝ)) (n:=∞)
  exact ((contMDiff_const.sub hs).mul (hr.sub contMDiff_const)).add
    (hs.mul ((hg'.sub contMDiff_const).sub contMDiff_const))

/-- Every actual interior critical point in the constructed band was rounded;
no isolated-point assumption occurs here. -/
theorem family_regular (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {s : ℝ} (hs : s∈Icc 0 1) {x : CappedCylinder (U:Set P)}
    (hx : |C.family s x|≤2*(C.b/200)) :
    ¬IsCriticalPointAt nativeModel (C.family s) x := by
  let := clusterFintype U F c
  rw [←isCriticalPointAt_transContinuousLinearEquiv_iff nativeModel fiveCoordinates]
  exact aggregateComparison_no_critical _ C.q (C.b/4) (C.b/200)
    (fun i=>(C.scales i).1) (fun i=>(C.scales i).2.2.2.2.symm.le)
    (by have hb:=C.b_pos; positivity) C.width (clusterChart_separated U F c C.a C.q)
    ((ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=nativeModel) fiveCoordinates).mpr hg)
    (fun x hx hcrit=>C.cover x hx
      ((isCriticalPointAt_transContinuousLinearEquiv_iff nativeModel fiveCoordinates g x).mp hcrit)) hs hx

theorem compact_strip (p : LevelCluster U g u v c)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (hpg : IsProperMap g) :
    IsCompact {z : CappedCylinder (U:Set P)×ℝ | |C.family z.2 z.1|≤2*(C.b/200) ∧ z.2∈Icc 0 1} := by
  let := clusterFintype U F c
  let : Nonempty (LevelCluster U g u v c) := ⟨p⟩
  exact isCompact_aggregateComparison_strip _ C.q (C.b/4) (C.b/200)
    (fun i=>(C.scales i).1) (fun i=>(C.scales i).2.2.2.2.symm.le)
    (clusterChart_separated U F c C.a C.q)
    ((ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=nativeModel) fiveCoordinates).mpr hg)
    (hpg.isCompact_preimage isCompact_Icc)

omit [T2Space P] in
theorem deep (p : LevelCluster U g u v c) {x : CappedCylinder (U:Set P)}
    (hx : g x≤c-C.b/4-((Real.sqrt C.b/2)^2+C.b/20)/2) :
    (∀s∈Icc (0:ℝ) 1,2*(C.b/200) < |C.family s x|) ∧
    (C.family 0 x≤0 ↔ C.family 1 x≤0) := by
  let := clusterFintype U F c
  let : Nonempty (LevelCluster U g u v c) := ⟨p⟩
  apply aggregateComparison_deep _ C.q (C.b/4) (C.b/200)
    (fun i=>(C.scales i).1) (fun i=>(C.scales i).2.2.2.2.symm.le)
    (clusterChart_separated U F c C.a C.q)
  intro i
  rw [(C.scales i).1,(C.scales i).2.1,(C.scales i).2.2.1]
  exact hx

/-- Genuine full-W open complement of all simultaneous modifications. -/
theorem protected_neighborhood :
    ∃O : Set (CappedCylinder (U:Set P)), IsOpen O ∧ protectedEnds U F⊆O ∧
      EqOn C.rounded (fun x=>g x+C.b/4) O ∧
      ∀s,EqOn (C.family s) (fun x=>g x-c+C.b/4*(1-2*s)) O :=
  ⟨C.regionᶜ,C.compact_region.isClosed.isOpen_compl,
    (fun _ hx hK=>Set.disjoint_left.mp C.region_protected hK hx),
    (fun _ hx=>C.rounded_outside hx),fun s _ hx=>C.family_outside hx s⟩

theorem product_germs
    (hforms : ∃NB NT : Set (CappedCylinder (U:Set P)), IsOpen NB ∧ IsOpen NT ∧
      range (bottom (U:Set P))⊆NB ∧ range (top (U:Set P))⊆NT ∧
      EqOn g (bottomForm U f₀) NB ∧ (∀z∈NT,z.val.1∈U) ∧ EqOn g (topForm U f₁) NT) :
    ∃NB NT : Set (CappedCylinder (U:Set P)), IsOpen NB ∧ IsOpen NT ∧
      range (bottom (U:Set P))⊆NB ∧ range (top (U:Set P))⊆NT ∧
      EqOn g (bottomForm U f₀) NB ∧ (∀z∈NT,z.val.1∈U) ∧ EqOn g (topForm U f₁) NT ∧
      (∀s,EqOn (C.family s) (fun z=>g z+(-c+C.b/4*(1-2*s))) NB) ∧
      (∀s,EqOn (C.family s) (fun z=>g z+(-c+C.b/4*(1-2*s))) NT) := by
  obtain ⟨NB,NT,hNB,hNT,hb,ht,hB,hTU,hT⟩ := hforms
  obtain ⟨O,hO,hends,_,hfamily⟩ := C.protected_neighborhood
  refine ⟨NB∩O,NT∩O,hNB.inter hO,hNT.inter hO,
    (fun z hz=>⟨hb hz,hends (Or.inl (Or.inl hz))⟩),
    (fun z hz=>⟨ht hz,hends (Or.inl (Or.inr hz))⟩),
    hB.mono inter_subset_left,(fun z hz=>hTU z hz.1),hT.mono inter_subset_left,?_,?_⟩ <;>
    intro s z hz <;> rw [hfamily s hz.2] <;> ring

omit [T2Space P] in
theorem end_values (hg₀ : g∘bottom (U:Set P)=f₀) (hg₁ : g∘top (U:Set P)=f₁) :
    (∀s x,C.family s (bottom (U:Set P) x)=f₀ x-c+C.b/4*(1-2*s)) ∧
    (∀s x,C.family s (top (U:Set P) x)=f₁ x-c+C.b/4*(1-2*s)) := by
  have hbo (x:P) : bottom (U:Set P) x∉C.region := fun hk=>
    Set.disjoint_left.mp C.region_protected hk (Or.inl (Or.inl ⟨x,rfl⟩))
  have hto (x:U) : top (U:Set P) x∉C.region := fun hk=>
    Set.disjoint_left.mp C.region_protected hk (Or.inl (Or.inr ⟨x,rfl⟩))
  exact ⟨fun s x=>by rw [C.family_outside (hbo x) s,show g (bottom (U:Set P) x)=f₀ x from congrFun hg₀ x],
    fun s x=>by rw [C.family_outside (hto x) s,show g (top (U:Set P) x)=f₁ x from congrFun hg₁ x]⟩

end ClusterScales
end Poincare4D.NativeFiniteCluster
