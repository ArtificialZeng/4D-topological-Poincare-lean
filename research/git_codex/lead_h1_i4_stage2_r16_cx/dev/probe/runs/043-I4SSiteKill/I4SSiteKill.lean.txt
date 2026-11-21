import I4SInteriorCollar
import I4SDiskClass

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C I3C I5X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def unitDiskBoundary : Set UnitDisk := {z | z.val ∈ sphere (0 : Disk 2) 1}

private def unitDiskBoundaryEquiv : unitDiskBoundary ≃ₜ CollarSphere where
  toFun z := ⟨z.val.val,z.property⟩
  invFun z := ⟨sphereIntoDisk z,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := sphereIntoDisk.continuous.subtype_mk _

private theorem continuous_disk_cast {k j : ℕ} (h : k = j) :
    Continuous (cast (congrArg Disk h)) := by
  subst j
  exact continuous_id

private theorem disk_cast_mem_ball {k j : ℕ} (h : k = j) (z : Disk k) :
    cast (congrArg Disk h) z ∈ closedBall (0 : Disk j) 1 ↔ z ∈ closedBall (0 : Disk k) 1 := by
  subst j
  rfl

private theorem disk_cast_mem_sphere {k j : ℕ} (h : k = j) (z : Disk k) :
    cast (congrArg Disk h) z ∈ sphere (0 : Disk j) 1 ↔ z ∈ sphere (0 : Disk k) 1 := by
  subst j
  rfl

/-- A filling whose entire attaching loop is on the frontier gives a
single interior site killing its specified relative class in every result.
The support is shrunk with closure inside the original open set. -/
theorem single_interior_site_kills_filling_class (R : OriginalRealization U) (n : ℕ)
    {X O : Set (W U)} (N : NeatFrontier U X) (hX : IsClosed X)
    (hK : IsCompact (compactCompl X)) (hO : IsOpen O) (hOi : O ⊆ interiorStratum U)
    (g : C(UnitDisk,X)) (hgO : ∀ z, (g z).val ∈ O)
    (hgF : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (g z).val ∈ frontier X)
    (c : integralRelativeHomology 2 unitDiskBoundary) :
    let hPair : MapsTo g unitDiskBoundary (minusBoundary n X) := fun z hz => Or.inl (hgF z hz)
    ∃ S : Fin 1 → HandleSiteR2 X N .subtract,
      (S 0).k = 2 ∧ (S 0).placement = .interior ∧
      ∃ V : Set (W U), IsOpen V ∧ (S 0).disk ⊆ V ∧ closure V ⊆ O ∧
        ∀ Res : HandleResultR2 X N .subtract S V,
          integralRelativeHomologyMap 2 (ContinuousMap.id X)
            (subset_minusBoundary_traceMinus n Res.nested)
            (integralRelativeHomologyMap 2 g hPair c) = 0 := by
  classical
  dsimp only
  obtain ⟨Q,hHom⟩ := i4NullLoopInteriorCollar_holds X O N hX hO hOi g hgO hgF
  obtain ⟨S,hk,hp,hDisk,hEq⟩ := interior_two_site_of_collar_request Q
  let raw : Disk 2 → W U := fun z => S.core (cast (congrArg Disk hk.symm) z)
  have hDis (z : UnitDisk) : raw z.val ∈ S.disk := by
    refine ⟨cast (congrArg Disk hk.symm) z.val, ?_, rfl⟩
    rw [hp]
    exact (disk_cast_mem_ball hk.symm z.val).mpr z.property
  have hAtt (z : UnitDisk) (hz : z ∈ unitDiskBoundary) : raw z.val ∈ frontier X := by
    rw [show raw z.val = Q.seed z.val from hEq hz]
    exact Q.attaching hz
  have hrX (z : UnitDisk) : raw z.val ∈ X := by
    by_cases hz : z ∈ unitDiskBoundary
    · exact hX.frontier_subset (hAtt z hz)
    · have hc : raw z.val ∈ coreSide X .subtract := by
        apply S.side
        refine ⟨cast (congrArg Disk hk.symm) z.val, ?_, rfl⟩
        rw [hp]
        exact ⟨(disk_cast_mem_ball hk.symm z.val).mpr z.property,
          fun hs => hz ((disk_cast_mem_sphere hk.symm z.val).mp hs)⟩
      exact interior_subset hc
  let f : C(UnitDisk,X) :=
    ⟨fun z => ⟨raw z.val,hrX z⟩,
      (S.smooth.continuous.comp ((continuous_disk_cast hk.symm).comp continuous_subtype_val)).subtype_mk _⟩
  let hf : MapsTo f unitDiskBoundary (minusBoundary n X) := fun z hz => Or.inl (hAtt z hz)
  let hg : MapsTo g unitDiskBoundary (minusBoundary n X) := fun z hz => Or.inl (hgF z hz)
  let j : C(frontier X,minusBoundary n X) :=
    ⟨fun z => ⟨⟨z.val,hX.frontier_subset z.property⟩,Or.inl z.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let e : C(unitDiskBoundary,CollarSphere) := ⟨unitDiskBoundaryEquiv,unitDiskBoundaryEquiv.continuous⟩
  let gS := collarDiskBoundary g hgF
  let qS : C(CollarSphere,frontier X) :=
    ⟨fun z => ⟨Q.seed z.val,Q.attaching z.property⟩,
      (Q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hh : (singularPairRestriction g hg).Homotopic (singularPairRestriction f hf) := by
    obtain ⟨H⟩ := (show gS.Homotopic qS from hHom)
    refine ⟨(ContinuousMap.Homotopy.comp (ContinuousMap.Homotopy.refl j)
      (H.compContinuousMap e)).cast ?_ ?_⟩
    · exact ContinuousMap.ext fun _ => rfl
    · apply ContinuousMap.ext
      intro z
      exact Subtype.ext (Subtype.ext (hEq z.property).symm)
  have hClass := relative_class_eq_of_attaching_homotopy R n N hK g f hg hf hh c
  have hD : IsCompact S.disk := by
    unfold HandleSiteR2.disk
    rw [hp]
    exact (isCompact_closedBall (0 : Disk S.k) 1).image S.smooth.continuous
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨V,hV,hDV,hVcl,_⟩ := exists_open_between_and_isCompact_closure hD hO hDisk
  refine ⟨fun _ => S,hk,hp,V,hV,hDV,hVcl,?_⟩
  intro Res
  change integralRelativeHomologyMap 2 (ContinuousMap.id X)
    (subset_minusBoundary_traceMinus n Res.nested) (integralRelativeHomologyMap 2 g hg c) = 0
  rw [hClass]
  refine trace_quotient_kills_supported_class n Res.nested f hf ?_ c
  intro z
  exact Or.inl (Res.retract_core.1 (Or.inr (mem_iUnion.mpr ⟨0,hDis z⟩)))

end Poincare4D.H1.Handle.I4S
