import Poincare4D.FiniteKinkChildrenAttachment
import Poincare4D.FiniteKinkBoundaryAtlas

/-! Actual common outer coordinates for any finite-kink child and a single
old child. Only the base radius changes; the entire normal disk is retained. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkAttachmentAtlas
open Set Metric Topology ContinuousMap Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkAtlas (OuterWindow)
variable {n:ℕ}

def oldCircle (n:ℕ) : sphere (0:Plane) (FiniteKinkPorts.outerRadius n)≃ₜsphere (0:Plane) 3 :=
  (FiniteOuterCoordinates.circleCoordinate n).trans BoundaryTubeMarking.circleCoordinate.symm

def oldTorus (n:ℕ) : FiniteKinkPorts.OuterTorus n≃ₜOuterTorus :=
  (oldCircle n).prodCongr (Homeomorph.refl _)

theorem oldCircle_coe (n:ℕ) (z:sphere (0:Plane) (FiniteKinkPorts.outerRadius n)) :
    (oldCircle n z:Plane)=FiniteKinkAtlas.scale n • (z:Plane) := by
  change (BoundaryTubeMarking.circleCoordinate.symm (FiniteOuterCoordinates.circleCoordinate n z):Plane)=_
  rw [BoundaryTubeMarking.circleCoordinate_symm_coe]
  have hz:FiniteKinkPorts.outerRadius n •
      ((AddCircle.homeomorphCircle one_ne_zero (FiniteOuterCoordinates.circleCoordinate n z):Circle):Plane)=(z:Plane) :=
    congrArg Subtype.val ((FiniteOuterCoordinates.circleCoordinate n).symm_apply_apply z)
  rw [←hz,smul_smul,FiniteKinkAtlas.scale_mul_radius]

theorem oldTorus_normal (n:ℕ) (a:FiniteKinkPorts.OuterTorus n) : (oldTorus n a).2=a.2 := rfl

theorem oldTorus_angle (n:ℕ) (a:FiniteKinkPorts.OuterTorus n) :
    BoundaryTubeMarking.circleCoordinate (oldTorus n a).1=FiniteOuterCoordinates.circleCoordinate n a.1 :=
  BoundaryTubeMarking.circleCoordinate.apply_symm_apply _

def outerCoordinateMark (n:ℕ) (a:FiniteKinkPorts.OuterTorus n) : OuterWindow n :=
  (⟨a.1,by
    change ‖(a.1:Plane)‖≤FiniteKinkPorts.outerRadius n ∧ FiniteKinkPorts.bandRadius n<‖(a.1:Plane)‖
    rw [mem_sphere_zero_iff_norm.mp a.1.2]
    exact ⟨le_rfl,by dsimp [FiniteKinkPorts.bandRadius];linarith⟩⟩,a.2)

theorem continuous_outerCoordinateMark (n:ℕ) : Continuous (outerCoordinateMark n) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

def childOldMap (n:ℕ) : OuterWindow n→Space false :=
  outsideInclusion false ∘ FiniteKinkAtlas.outerOld

def childNewMap (sign:Fin n→Bool) : OuterWindow n→FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.outsideInclusion sign ∘ FiniteKinkAtlas.outerNew

theorem isOpenEmbedding_childOldMap (n:ℕ) : IsOpenEmbedding (childOldMap n) :=
  TwoKinkAtlas.isOpenEmbedding_lowerWindow (localPorts false) outsidePorts (injective_localPorts false)
    isClosedEmbedding_outsidePorts.isClosed_range (FiniteKinkAtlas.outerOld (n:=n))
    (FiniteKinkAtlas.isOpenEmbedding_outerOld (n:=n)) (FiniteKinkAtlas.outerOld_misses (n:=n))

theorem isOpenEmbedding_childNewMap (sign:Fin n→Bool) : IsOpenEmbedding (childNewMap sign) :=
  TwoKinkAtlas.isOpenEmbedding_lowerWindow (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
    (FiniteKinkPlumbing.injective_localPorts sign) (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range
    FiniteKinkAtlas.outerNew FiniteKinkAtlas.isOpenEmbedding_outerNew FiniteKinkAtlas.outerNew_misses

theorem childOldMap_mark (n:ℕ) (a:FiniteKinkPorts.OuterTorus n) :
    childOldMap n (outerCoordinateMark n a)=outerMark false (oldTorus n a) := by
  apply congrArg (outsideInclusion false)
  apply Prod.ext
  · apply Subtype.ext
    exact (oldCircle_coe n a.1).symm
  · rfl

theorem childNewMap_mark (sign:Fin n→Bool) (a:FiniteKinkPorts.OuterTorus n) :
    childNewMap sign (outerCoordinateMark n a)=FiniteKinkPlumbing.outerMark sign a := rfl

theorem old_mark_mem_range (n:ℕ) (a:OuterTorus) : outerMark false a∈range (childOldMap n) := by
  refine ⟨outerCoordinateMark n ((oldTorus n).symm a),?_⟩
  rw [childOldMap_mark,Homeomorph.apply_symm_apply]

theorem new_mark_mem_range (sign:Fin n→Bool) (a:FiniteKinkPorts.OuterTorus n) :
    FiniteKinkPlumbing.outerMark sign a∈range (childNewMap sign) :=
  ⟨outerCoordinateMark n a,childNewMap_mark sign a⟩

theorem childOldMap_mem_mark_iff (n:ℕ) (x:OuterWindow n) :
    childOldMap n x∈range (outerMark false) ↔ ‖(x.1:Plane)‖=FiniteKinkPorts.outerRadius n := by
  constructor
  · rintro ⟨a,ha⟩
    have he:3=‖FiniteKinkAtlas.scale n • (x.1:Plane)‖ := by
      have hp:=congrArg (fun z:Outside=>‖(z.1:Plane)‖)
        ((isClosedEmbedding_outsideInclusion false).injective ha)
      exact (mem_sphere_zero_iff_norm.mp a.1.2).symm.trans hp
    rw [FiniteKinkAtlas.norm_scale] at he
    have hs:=FiniteKinkAtlas.scale_pos n
    have hr:=FiniteKinkAtlas.scale_mul_radius n
    nlinarith
  · intro h
    let a:FiniteKinkPorts.OuterTorus n := (⟨x.1,mem_sphere_zero_iff_norm.mpr h⟩,x.2)
    refine ⟨oldTorus n a,?_⟩
    exact (childOldMap_mark n a).symm

theorem childNewMap_mem_mark_iff (sign:Fin n→Bool) (x:OuterWindow n) :
    childNewMap sign x∈range (FiniteKinkPlumbing.outerMark sign) ↔ ‖(x.1:Plane)‖=FiniteKinkPorts.outerRadius n := by
  constructor
  · rintro ⟨a,ha⟩
    have hp:=congrArg (fun p:FiniteKinkPorts.Outside n=>‖(p.1:Plane)‖)
      ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective ha)
    exact hp.symm.trans (mem_sphere_zero_iff_norm.mp a.1.2)
  · intro h
    let a:FiniteKinkPorts.OuterTorus n := (⟨x.1,mem_sphere_zero_iff_norm.mpr h⟩,x.2)
    exact ⟨a,rfl⟩

theorem child_boundary_iff (sign:Fin n→Bool) (x:OuterWindow n) :
    childOldMap n x∈GlobalPlumbingBoundaryDefs.boundarySet false ↔
      childNewMap sign x∈FiniteKinkBoundary.boundarySet sign :=
  FiniteKinkBoundary.outer_window_boundary_iff sign x
end Poincare4D.FiniteKinkAttachmentAtlas
