import RetainedPieceCoreCover
import OriginalProtectedSmoothRetainedHalfhandleFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualHalfhandleEndpointConnections
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalCollaredNeatTubeFamily BoundaryCompatibleNeatFamily
  ActualSmoothRetainedHalfhandle ActualWholeCalibratedHalfhandle

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ} {N : ℕ}

namespace Bottom
variable {D : Set P} {p q : Fin N → P} {γ : Fin N → ℝ → P}
  {V : Fin N → Set P} {T : ∀ i, RegularArcTube D (p i) (q i)}
  {B : TransverseTubeFamily R.bottom_function (R.inputs.level m) D p q γ V T}
  (C : RetainedTubeFamily B {z : P | bottom (U:Set P) z ∈ retainedSet R m})
  (F : BoundaryCompatibleFamily C R.function (bottom (U:Set P)))
  (G : ∀ x : Σ i : Fin N, Fin (C.pieces i).count,
    BottomSmoothRetainedHalfhandle R m (F.charted.collars x) (F.halfspaces x))

/-- The literal old tail plus the SAME already chosen actual whole images on
this physical end. No endpoints, tube, path or halfhandle is reselected. -/
def Anew : Set (CappedCylinder (U:Set P)) :=
  retainedSet R m ∪ ⋃ x : Σ i : Fin N, Fin (C.pieces i).count,
    range (G x).calibrated.map

/-- Every complete removed piece core is literally on the zero face of its
SAME actual halfhandle; the original core clock and normal-zero label agree. -/
theorem piece_core_mem (i : Fin N) (k : Fin (C.pieces i).count)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    bottom (U:Set P) (((C.pieces i).piece k).center u) ∈ Anew C F G := by
  let x : Σ i : Fin N, Fin (C.pieces i).count := ⟨i, k⟩
  let v : Metric.closedBall (0 : Fin 3 → ℝ) (G x).calibrated.base.radius :=
    ⟨0, Metric.mem_closedBall_self (G x).calibrated.base.radius_pos.le⟩
  let z : ClosedArcTubeDomain (G x).calibrated.base.radius := (⟨u, hu⟩, v)
  have he : (G x).calibrated.map (z, 0) =
      bottom (U:Set P) (((C.pieces i).piece k).center u) := by
    rw [(G x).calibrated.zero_original]
    apply congrArg (bottom (U:Set P))
    exact (F.charted.collars x).neat.map_axis ⟨u, hu⟩
  exact Or.inr (mem_iUnion.mpr ⟨x, ⟨(z, 0), he⟩⟩)

/-- The ENTIRE SAME original pushed parent core, including every retained
segment and every removed excursion, lies in the literal modified physical
trace. This is derived from complete interval enumeration, not supplied. -/
theorem parent_core_mem (i : Fin N) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    bottom (U:Set P) (((B.push i).outgoing (B.regions i).2.2).center t) ∈
      Anew C F G := by
  rcases parent_core_covered (C.pieces i) ht with h | h
  · exact Or.inl h
  · obtain ⟨k, hk⟩ := mem_iUnion.mp h
    obtain ⟨u, hu, he⟩ := hk
    rw [← he]
    exact piece_core_mem C F G i k u hu

/-- A genuine Path with the ORIGINAL p_i,q_i endpoints and the SAME pushed
parent curve as its forward map. -/
def parentPath (i : Fin N) : Path (p i) (q i) :=
  Path.ofLine (((B.push i).outgoing (B.regions i).2.2).smooth.continuous.continuousOn)
    ((B.push i).outgoing (B.regions i).2.2).initial
    ((B.push i).outgoing (B.regions i).2.2).terminal

@[simp] theorem parentPath_apply (i : Fin N) (t : unitInterval) :
    parentPath (B:=B) i t = ((B.push i).outgoing (B.regions i).2.2).center t := rfl

/-- Every original endpoint pair is now joined inside the actual modified
physical trace. This is a selected-pair result, not global pi0 injectivity. -/
theorem original_endpoints_joined (i : Fin N) :
    JoinedIn (bottom (U:Set P) ⁻¹' Anew C F G) (p i) (q i) := by
  refine ⟨parentPath (B:=B) i, ?_⟩
  intro t
  exact parent_core_mem C F G i t t.property

end Bottom

namespace Top
variable {D : Set U} {p q : Fin N → U} {γ : Fin N → ℝ → U}
  {V : Fin N → Set U} {T : ∀ i, RegularArcTube D (p i) (q i)}
  {B : TransverseTubeFamily R.top_function (R.inputs.level m) D p q γ V T}
  (C : RetainedTubeFamily B {z : U | top (U:Set P) z ∈ retainedSet R m})
  (F : BoundaryCompatibleFamily C R.function (top (U:Set P)))
  (G : ∀ x : Σ i : Fin N, Fin (C.pieces i).count,
    TopSmoothRetainedHalfhandle R m (F.charted.collars x) (F.halfspaces x))

/-- The literal old tail plus the SAME already chosen actual whole images on
this physical end. No endpoints, tube, path or halfhandle is reselected. -/
def Anew : Set (CappedCylinder (U:Set P)) :=
  retainedSet R m ∪ ⋃ x : Σ i : Fin N, Fin (C.pieces i).count,
    range (G x).calibrated.map

/-- Every complete removed piece core is literally on the zero face of its
SAME actual halfhandle; the original core clock and normal-zero label agree. -/
theorem piece_core_mem (i : Fin N) (k : Fin (C.pieces i).count)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    top (U:Set P) (((C.pieces i).piece k).center u) ∈ Anew C F G := by
  let x : Σ i : Fin N, Fin (C.pieces i).count := ⟨i, k⟩
  let v : Metric.closedBall (0 : Fin 3 → ℝ) (G x).calibrated.base.radius :=
    ⟨0, Metric.mem_closedBall_self (G x).calibrated.base.radius_pos.le⟩
  let z : ClosedArcTubeDomain (G x).calibrated.base.radius := (⟨u, hu⟩, v)
  have he : (G x).calibrated.map (z, 0) =
      top (U:Set P) (((C.pieces i).piece k).center u) := by
    rw [(G x).calibrated.zero_original]
    apply congrArg (top (U:Set P))
    exact (F.charted.collars x).neat.map_axis ⟨u, hu⟩
  exact Or.inr (mem_iUnion.mpr ⟨x, ⟨(z, 0), he⟩⟩)

/-- The ENTIRE SAME original pushed parent core, including every retained
segment and every removed excursion, lies in the literal modified physical
trace. This is derived from complete interval enumeration, not supplied. -/
theorem parent_core_mem (i : Fin N) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    top (U:Set P) (((B.push i).outgoing (B.regions i).2.2).center t) ∈
      Anew C F G := by
  rcases parent_core_covered (C.pieces i) ht with h | h
  · exact Or.inl h
  · obtain ⟨k, hk⟩ := mem_iUnion.mp h
    obtain ⟨u, hu, he⟩ := hk
    rw [← he]
    exact piece_core_mem C F G i k u hu

/-- A genuine Path with the ORIGINAL p_i,q_i endpoints and the SAME pushed
parent curve as its forward map. -/
def parentPath (i : Fin N) : Path (p i) (q i) :=
  Path.ofLine (((B.push i).outgoing (B.regions i).2.2).smooth.continuous.continuousOn)
    ((B.push i).outgoing (B.regions i).2.2).initial
    ((B.push i).outgoing (B.regions i).2.2).terminal

@[simp] theorem parentPath_apply (i : Fin N) (t : unitInterval) :
    parentPath (B:=B) i t = ((B.push i).outgoing (B.regions i).2.2).center t := rfl

/-- Every original endpoint pair is now joined inside the actual modified
physical trace. This is a selected-pair result, not global pi0 injectivity. -/
theorem original_endpoints_joined (i : Fin N) :
    JoinedIn (top (U:Set P) ⁻¹' Anew C F G) (p i) (q i) := by
  refine ⟨parentPath (B:=B) i, ?_⟩
  intro t
  exact parent_core_mem C F G i t t.property

end Top

end Poincare4D.ActualHalfhandleEndpointConnections
