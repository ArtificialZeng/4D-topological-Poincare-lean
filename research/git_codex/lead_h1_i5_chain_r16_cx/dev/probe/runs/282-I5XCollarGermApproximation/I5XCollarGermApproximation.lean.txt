import I5XCollarGermFill
import I5XCollarExports

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

structure I5RegularCircleGerm (X B : Set (W U)) where
  read : Disk 2 → W U
  smooth : ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ read ({0} : Set (Disk 2))ᶜ
  inside : MapsTo read ({0} : Set (Disk 2))ᶜ (B ∩ interiorStratum U)
  on_level : MapsTo read (sphere 0 1) (frontier X)
  injOn : InjOn read (sphere 0 1)
  tangent : ∀ z ∈ sphere (0 : Disk 2) 1, ∀ v : Disk 2,
    fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z v = 0 →
    mfderiv 𝓘(ℝ,Disk 2) nativeModel read z v = 0 → v = 0

private theorem collar_sphere_nonzero {z : Disk 2} (hz : z ∈ sphere (0 : Disk 2) 1) :
    z ∈ ({0} : Set (Disk 2))ᶜ := by
  have he := mem_sphere_zero_iff_norm.mp hz
  intro h
  have hz₀ := mem_singleton_iff.mp h
  simp [hz₀] at he

private theorem I5RegularCircleGerm.sphere_continuous {X B : Set (W U)}
    (C : I5RegularCircleGerm X B) : Continuous (fun q : CollarSphere => C.read q.val) :=
  (continuousOn_iff_continuous_domRestrict.mp
    (C.smooth.continuousOn.mono fun _ hz => collar_sphere_nonzero hz))

def I5RegularCircleGerm.frontierRead {X B : Set (W U)} (C : I5RegularCircleGerm X B) :
    C(CollarCircle,frontier X) :=
  (⟨fun q : CollarSphere => ⟨C.read q.val,C.on_level q.property⟩,
    C.sphere_continuous.subtype_mk _⟩ : C(CollarSphere,frontier X)).comp
    ⟨collarCircleToSphere,collarCircleToSphere.continuous⟩

theorem marked_circle_of_null_germ {X B : Set (W U)} (A : I5RegularCircleGerm X B)
    (H : (ambientCollarLoop A.frontierRead).Homotopy
      (Path.refl (A.frontierRead (collarTurn 0)).val))
    (hH : ∀ z, H z ∈ B ∩ interiorStratum U) :
    ∃ C : I5MarkedRegularCircle X B, EqOn C.circle.map A.read (sphere 0 1) ∧
      C.frontierRead = A.frontierRead := by
  let f : C(CollarSphere,↥(B ∩ interiorStratum U)) :=
    ⟨fun q => ⟨A.read q.val,A.inside (collar_sphere_nonzero q.property)⟩,
      A.sphere_continuous.subtype_mk _⟩
  obtain ⟨p,⟨G⟩⟩ := collar_sphere_read_null f (fun _ => rfl) H hH
  obtain ⟨m,hm,hma⟩ := smooth_disk2_read_of_null_germ A.smooth A.inside inter_subset_right
    f (fun _ => rfl) G
  have heq : EqOn m A.read (sphere 0 1) := by
    intro z hz
    apply hma
    change (3/4 : ℝ) ≤ ‖z‖
    rw [mem_sphere_zero_iff_norm.mp hz]
    norm_num
  let C : I5MarkedRegularCircle X B := {
    circle := {
      map := m
      smooth := hm
      injOn := A.injOn.congr heq.symm
      in_frontier := by rintro _ ⟨z,hz,rfl⟩; rw [heq hz]; exact A.on_level hz
      in_band := by
        rintro _ ⟨z,hz,rfl⟩
        rw [heq hz]
        exact (A.inside (collar_sphere_nonzero hz)).1
      in_interior := by
        rintro _ ⟨z,hz,rfl⟩
        rw [heq hz]
        exact (A.inside (collar_sphere_nonzero hz)).2 }
    tangent := by
      intro z hz v hv hv0
      have hOpen : IsOpen {w : Disk 2 | 3/4 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hzO : z ∈ {w : Disk 2 | 3/4 < ‖w‖} := by
        change (3/4 : ℝ) < ‖z‖
        rw [mem_sphere_zero_iff_norm.mp hz]
        norm_num
      have hnear : m =ᶠ[𝓝 z] A.read := by
        filter_upwards [hOpen.mem_nhds hzO] with w hw
        exact hma (show (3/4 : ℝ) ≤ ‖w‖ from (show (3/4 : ℝ) < ‖w‖ from hw).le)
      exact A.tangent z hz v hv
        ((congrArg (fun L : Disk 2 →L[ℝ] DGP.nativeCoords => L v)
          (DGP.model_mfderiv_eq_of_eventuallyEq hnear)).symm.trans hv0) }
  refine ⟨C,heq,?_⟩
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  exact heq (collarCircleToSphere q).property

/-- The remaining general-position input asks for embedded, disjoint
circles with smooth germs and free tracks inside the original band. -/
def I5InteriorCircleGermApproximationLeaf (U : Opens P) : Prop :=
  ∀ (X : Set (W U)) (_N : NeatFrontier U X) (B : Set (W U)), IsOpen B →
    ∀ (k : ℕ) (f : Fin k → C(CollarCircle,frontier X)),
      I5C.GeneratesPi1Normal (fun i => f i (collarTurn 0)) (fun i => readCollarLoop (f i)) →
      (∀ i q, (f i q).val ∈ B ∩ interiorStratum U) →
      (∀ i, ∃ F : (ambientCollarLoop (f i)).Homotopy (Path.refl (f i (collarTurn 0)).val),
        ∀ z, F z ∈ B ∩ interiorStratum U) →
      ∃ A : Fin k → I5RegularCircleGerm X B,
        Pairwise (fun i j => Disjoint ((A i).read '' sphere 0 1) ((A j).read '' sphere 0 1)) ∧
        ∀ i, ∃ H : (f i).Homotopy (A i).frontierRead, ∀ z, (H z).val ∈ B

theorem i5InteriorMarkedCircleApproximation_of_germs
    (h : I5InteriorCircleGermApproximationLeaf U) : I5InteriorMarkedCircleApproximationLeaf U := by
  intro X N B hB k f hgen hInside hnull
  obtain ⟨A,hA,hH⟩ := h X N B hB k f hgen hInside hnull
  choose H hHB using hH
  have hF (i : Fin k) : ∃ F : (ambientCollarLoop (A i).frontierRead).Homotopy
      (Path.refl ((A i).frontierRead (collarTurn 0)).val), ∀ z, F z ∈ B ∩ interiorStratum U := by
    obtain ⟨F,hF⟩ := hnull i
    exact collar_null_after_free_track hB (H i) (hHB i) F (fun z => (hF z).1)
      (fun q => ((A i).inside (collar_sphere_nonzero (collarCircleToSphere q).property)).2)
  choose F hFB using hF
  choose C hCA hRead using fun i => marked_circle_of_null_germ (A i) (F i) (hFB i)
  refine ⟨C,?_,?_⟩
  · intro i j hij
    rw [image_congr (hCA i),image_congr (hCA j)]
    exact hA hij
  · intro i
    rw [hRead i]
    exact ⟨H i,hHB i⟩

theorem i5GeometryW_of_diskGeneralPosition_and_circleGerms (R : OriginalRealization U)
    (h : DGP.DiskGeneralPosition U) (hGerms : I5InteriorCircleGermApproximationLeaf U) :
    i5GeometryW R :=
  i5GeometryW_of_diskGeneralPosition R h (i5InteriorMarkedCircleApproximation_of_germs hGerms)

end Poincare4D.H1.Handle.I5X
