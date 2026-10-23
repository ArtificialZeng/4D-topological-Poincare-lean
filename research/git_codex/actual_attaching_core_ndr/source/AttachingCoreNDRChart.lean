import AttachingCoreNDRCoordinates

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAttachingCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing ActualStageSpineRelativeCollapse
variable {B : Type*} [TopologicalSpace B] {R : ℝ}

def chartInverse (hR : 0 < R) (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e) :
    B → TubeCoordinates R := by
  let : Nonempty (TubeCoordinates R) := ⟨(0,⟨0,by simpa using hR⟩)⟩
  exact fun b => (he.toOpenPartialHomeomorph e).symm b

theorem chartInverse_left (hR : 0 < R) (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e)
    (p : TubeCoordinates R) : chartInverse hR e he (e p) = p := by
  let : Nonempty (TubeCoordinates R) := ⟨(0,⟨0,by simpa using hR⟩)⟩
  exact he.toOpenPartialHomeomorph_left_inv e

theorem chartInverse_right (hR : 0 < R) (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e)
    {b : B} (hb : b ∈ range e) : e (chartInverse hR e he b) = b := by
  let : Nonempty (TubeCoordinates R) := ⟨(0,⟨0,by simpa using hR⟩)⟩
  exact he.toOpenPartialHomeomorph_right_inv e hb

theorem continuousOn_chartInverse (hR : 0 < R) (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e) :
    ContinuousOn (chartInverse hR e he) (range e) := by
  let : Nonempty (TubeCoordinates R) := ⟨(0,⟨0,by simpa using hR⟩)⟩
  simpa [chartInverse] using (he.toOpenPartialHomeomorph e).continuousOn_invFun

def closedCoordinateInclusion (ρ : ℝ) (hρ : ρ < R) :
    loopCircle × closedBall (0 : Plane) ρ → TubeCoordinates R :=
  fun p => (p.1,⟨p.2,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.2).trans_lt hρ)⟩)

theorem continuous_closedCoordinateInclusion (ρ : ℝ) (hρ : ρ < R) :
    Continuous (closedCoordinateInclusion ρ hρ) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

def compactTube (ρ : ℝ) (hρ : ρ < R) (e : C(TubeCoordinates R,B)) : Set B :=
  range (e ∘ closedCoordinateInclusion ρ hρ)

theorem isCompact_compactTube (ρ : ℝ) (hρ : ρ < R) (e : C(TubeCoordinates R,B)) :
    IsCompact (compactTube ρ hρ e) :=
  isCompact_range (e.continuous.comp (continuous_closedCoordinateInclusion ρ hρ))

theorem compactTube_subset (ρ : ℝ) (hρ : ρ < R) (e : C(TubeCoordinates R,B)) :
    compactTube ρ hρ e ⊆ range e := by
  rintro _ ⟨p,rfl⟩
  exact ⟨_,rfl⟩

theorem chart_mem_compactTube_iff (ρ : ℝ) (hρ : ρ < R)
    (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e) (p : TubeCoordinates R) :
    e p ∈ compactTube ρ hρ e ↔ ‖(p.2 : Plane)‖ ≤ ρ := by
  constructor
  · rintro ⟨q,hq⟩
    have hh : closedCoordinateInclusion ρ hρ q = p := he.injective hq
    rw [←hh]
    exact mem_closedBall_zero_iff.mp q.2.2
  · intro hp
    refine ⟨(p.1,⟨p.2,mem_closedBall_zero_iff.mpr hp⟩),?_⟩
    rfl

end Poincare4D.ActualAttachingCoreNDR
