import Poincare4D.TraceSpanReduction
import Poincare4D.FiniteChildTraceHomotopy
import Poincare4D.FiniteParentTraceHomotopy

/-! Actual full finite solid-torus trace reduction to its circle trace.
The normal radial deformation is fiber-preserving and fixes the zero section.
Both genuine quotient maps preserve the original children and parent. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.FiniteTraceCircleReduction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open GlobalSelfPlumbing FiniteKinkCoreGraph
variable {n : ℕ}

abbrev CircleTrace (n : ℕ) := Σ _k : Fin n, loopCircle

def circleProjection (count : Fin n → ℕ) :
    C(FiniteKinkMarkedAttachment.Trace count,CircleTrace n) :=
  ⟨fun a=>⟨a.1,FiniteOuterCoordinates.circleCoordinate (count a.1) a.2.1⟩,
    continuous_sigma fun k=>continuous_sigmaMk.comp
      ((FiniteOuterCoordinates.circleCoordinate (count k)).continuous.comp continuous_fst)⟩

def zeroSection (count : Fin n → ℕ) :
    C(CircleTrace n,FiniteKinkMarkedAttachment.Trace count) :=
  ⟨fun a=>⟨a.1,((FiniteOuterCoordinates.circleCoordinate (count a.1)).symm a.2,
      GlobalPlumbingCore.normalZero)⟩,
    continuous_sigma fun k=>continuous_sigmaMk.comp
      ((FiniteOuterCoordinates.circleCoordinate (count k)).symm.continuous.prodMk continuous_const)⟩

theorem projection_section (count : Fin n → ℕ) (a : CircleTrace n) :
    circleProjection count (zeroSection count a)=a := by
  rcases a with ⟨k,z⟩
  change (⟨k,FiniteOuterCoordinates.circleCoordinate (count k)
    ((FiniteOuterCoordinates.circleCoordinate (count k)).symm z)⟩ : CircleTrace n)=⟨k,z⟩
  rw [Homeomorph.apply_symm_apply]

def radialFamily (count : Fin n → ℕ) :
    (Σ k : Fin n, FiniteKinkPorts.OuterTorus (count k) × I) → FiniteKinkMarkedAttachment.Trace count :=
  fun a=>⟨a.1,(a.2.1.1,FiniteChildTraceHomotopy.normalAt a.2.2 a.2.1.2)⟩

theorem continuous_radialFamily (count : Fin n → ℕ) : Continuous (radialFamily count) := by
  apply continuous_sigma
  intro k
  exact continuous_sigmaMk.comp
    ((continuous_fst.comp continuous_fst).prodMk
      (FiniteChildTraceHomotopy.continuous_normalAt.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))

def radialTraceHomotopy (count : Fin n → ℕ) :
    (ContinuousMap.id (FiniteKinkMarkedAttachment.Trace count)).Homotopy
      ((zeroSection count).comp (circleProjection count)) where
  toFun:=radialFamily count ∘ FiniteChildTraceHomotopy.distribute
  continuous_toFun:=(continuous_radialFamily count).comp FiniteChildTraceHomotopy.distribute.continuous
  map_zero_left a:=by
    change (⟨a.1,(a.2.1,FiniteChildTraceHomotopy.normalAt 0 a.2.2)⟩ :
      FiniteKinkMarkedAttachment.Trace count)=a
    rw [FiniteChildTraceHomotopy.normalAt_zero]
  map_one_left a:=by
    change (⟨a.1,(a.2.1,FiniteChildTraceHomotopy.normalAt 1 a.2.2)⟩ :
      FiniteKinkMarkedAttachment.Trace count)=
      ⟨a.1,((FiniteOuterCoordinates.circleCoordinate (count a.1)).symm
        (FiniteOuterCoordinates.circleCoordinate (count a.1) a.2.1),GlobalPlumbingCore.normalZero)⟩
    rw [FiniteChildTraceHomotopy.normalAt_one,Homeomorph.symm_apply_apply]

theorem projection_radial (count : Fin n → ℕ) (u : I)
    (a : FiniteKinkMarkedAttachment.Trace count) :
    circleProjection count (radialTraceHomotopy count (u,a))=circleProjection count a := rfl

theorem radial_fixed_section (count : Fin n → ℕ) (u : I) (a : CircleTrace n) :
    radialTraceHomotopy count (u,zeroSection count a)=zeroSection count a := by
  have hz : FiniteChildTraceHomotopy.normalAt u GlobalPlumbingCore.normalZero=
      GlobalPlumbingCore.normalZero := by
    apply Subtype.ext
    simp [FiniteChildTraceHomotopy.normalAt,GlobalPlumbingCore.normalZero]
  change (⟨a.1,((FiniteOuterCoordinates.circleCoordinate (count a.1)).symm a.2,
    FiniteChildTraceHomotopy.normalAt u GlobalPlumbingCore.normalZero)⟩ :
      FiniteKinkMarkedAttachment.Trace count)=_
  rw [hz]
  rfl

def circleChild (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool) :
    C(CircleTrace n,FiniteKinkMarkedAttachment.Children sign) :=
  ⟨fun a=>⟨a.1,FiniteChildTraceHomotopy.basepoint (sign a.1)⟩,
    by
      apply continuous_sigma
      intro k
      change Continuous (fun _ : loopCircle =>
        (⟨k,FiniteChildTraceHomotopy.basepoint (sign k)⟩ : FiniteKinkMarkedAttachment.Children sign))
      exact continuous_const⟩

def circleParent (n : ℕ) : C(CircleTrace n,PinchedInterval n) :=
  ⟨fun a=>FiniteKinkFundamentalGroup.pinchedCircle n a.1 a.2,
    continuous_sigma fun k=>(FiniteKinkFundamentalGroup.pinchedCircle n k).continuous⟩

theorem child_pullback (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool) :
    (circleChild count sign).comp (circleProjection count)=
      FiniteChildTraceHomotopy.componentConstants sign := rfl

theorem parent_pullback (count : Fin n → ℕ) :
    (circleParent n).comp (circleProjection count)=FiniteParentTraceHomotopy.canonicalMark count := rfl

abbrev SolidTraceSpan (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool) :=
  Span (FiniteChildTraceHomotopy.componentConstants sign)
    (FiniteParentTraceHomotopy.canonicalMark count)
abbrev CircleTraceSpan (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool) :=
  Span (circleChild count sign) (circleParent n)

/-- The trace projection and zero section give actual double-cylinder maps;
their inverse homotopy descends the genuine normal radial homotopy. -/
def spanEquiv (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool) :
    SolidTraceSpan count sign ≃ₕ CircleTraceSpan count sign :=
  TraceSpanReduction.spanEquiv (circleChild count sign) (circleParent n)
    (circleProjection count) (zeroSection count) (projection_section count)
    (radialTraceHomotopy count) (projection_radial count)

def radialDeformation (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool) :=
  TraceSpanReduction.deformation (circleChild count sign) (circleParent n)
    (circleProjection count) (zeroSection count) (projection_section count)
    (radialTraceHomotopy count) (projection_radial count)

theorem spanEquiv_product (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool)
    (a : FiniteKinkMarkedAttachment.Trace count) (t : I) :
    spanEquiv count sign (cell (FiniteChildTraceHomotopy.componentConstants sign)
      (FiniteParentTraceHomotopy.canonicalMark count)
      (mappingCylinderProduct (FiniteChildTraceHomotopy.componentConstants sign) (a,t)))=
      cell (circleChild count sign) (circleParent n)
        (mappingCylinderProduct (circleChild count sign) (circleProjection count a,t)) := rfl

theorem spanEquiv_symm_product (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool)
    (a : CircleTrace n) (t : I) :
    (spanEquiv count sign).invFun (cell (circleChild count sign) (circleParent n)
      (mappingCylinderProduct (circleChild count sign) (a,t)))=
      cell (FiniteChildTraceHomotopy.componentConstants sign)
        (FiniteParentTraceHomotopy.canonicalMark count)
        (mappingCylinderProduct (FiniteChildTraceHomotopy.componentConstants sign) (zeroSection count a,t)) := rfl

theorem spanEquiv_child (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool)
    (b : FiniteKinkMarkedAttachment.Children sign) :
    spanEquiv count sign (cell (FiniteChildTraceHomotopy.componentConstants sign)
      (FiniteParentTraceHomotopy.canonicalMark count)
      (mappingCylinderOriginal (FiniteChildTraceHomotopy.componentConstants sign) b))=
      cell (circleChild count sign) (circleParent n)
        (mappingCylinderOriginal (circleChild count sign) b) := rfl

theorem spanEquiv_parent (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool) (p : PinchedInterval n) :
    spanEquiv count sign (lower (FiniteChildTraceHomotopy.componentConstants sign)
      (FiniteParentTraceHomotopy.canonicalMark count) p)=lower (circleChild count sign) (circleParent n) p := rfl

theorem spanEquiv_symm_child (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool)
    (b : FiniteKinkMarkedAttachment.Children sign) :
    (spanEquiv count sign).invFun (cell (circleChild count sign) (circleParent n)
      (mappingCylinderOriginal (circleChild count sign) b))=
      cell (FiniteChildTraceHomotopy.componentConstants sign)
        (FiniteParentTraceHomotopy.canonicalMark count)
        (mappingCylinderOriginal (FiniteChildTraceHomotopy.componentConstants sign) b) := rfl

theorem spanEquiv_symm_parent (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool) (p : PinchedInterval n) :
    (spanEquiv count sign).invFun (lower (circleChild count sign) (circleParent n) p)=
      lower (FiniteChildTraceHomotopy.componentConstants sign)
        (FiniteParentTraceHomotopy.canonicalMark count) p := rfl

/-- The original cylinder parameter t is unchanged throughout this entire
actual descended normal deformation. -/
theorem radialDeformation_product (count : Fin n → ℕ) (sign : ∀ k,Fin (count k)→Bool)
    (u : I) (a : FiniteKinkMarkedAttachment.Trace count) (t : I) :
    radialDeformation count sign (u,cell (FiniteChildTraceHomotopy.componentConstants sign)
      (FiniteParentTraceHomotopy.canonicalMark count)
      (mappingCylinderProduct (FiniteChildTraceHomotopy.componentConstants sign) (a,t)))=
      cell (FiniteChildTraceHomotopy.componentConstants sign)
        (FiniteParentTraceHomotopy.canonicalMark count)
        (mappingCylinderProduct (FiniteChildTraceHomotopy.componentConstants sign)
          (radialTraceHomotopy count (u,a),t)) := rfl

end Poincare4D.FiniteTraceCircleReduction
