import I3CReflectedCircleRead
import I3CReflectedRegularLevel
import I3CCircleSlice
import I3CMarkedContourScalar

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C
open DifferentialGeometry.Topology Section10Skeleton OriginalCountableMorseDecomposition
open ProperCobordism NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {X : Set (W U)} {N : NeatFrontier U X} {s : Side}

/-- A component of the actual frontier preimage touching the unit circle
is an embedded arc with its two endpoints on the circle. -/
theorem actual_contour_component_arc {B V : Set (W U)} {Q : DGP.AdmittedDisk N B V (Disk 2)}
    (G : DGP.RelativeDiskResult Q) (M : ExchangeBoundaryMark N s G.read)
    {p : Disk 2} (hp : p ∈ diskFrontierPreimage N G.read) (hSphere : p ∈ cutCircle) :
    ∃ α : unitInterval → Disk 2, IsEmbedding α ∧
      range α = connectedComponentIn (diskFrontierPreimage N G.read) p ∧
      α 0 ∈ cutCircle ∧ α 1 ∈ cutCircle ∧
      ∀ t, t ≠ 0 → t ≠ 1 → α t ∈ cutBall := by
  let f := N.ρ ∘ G.read
  have hf : ContDiffOn ℝ ∞ f cutDisk :=
    contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn G.smooth)
  have hInt (z : Disk 2) (hz : z ∈ cutBall) (hL : f z = N.c) : fderiv ℝ f z ≠ 0 := by
    have h := G.regular _ (ball_subset_closedBall hz) hL
    rwa [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)] at h
  obtain ⟨a,ha,hCenter⟩ := choose_reflected_disk_center (f := f) (c := N.c)
    (hInt 0 (mem_ball_self one_pos))
  let φ := reflectedDisk a
  let g := f ∘ φ
  have hg : ContDiff ℝ ∞ g := contDiffOn_univ.mp
    (hf.comp (reflectedDisk_smooth a).contDiffOn (reflectedDisk_maps ha))
  have hReg (z : Disk 2) (hz : g z = N.c) : fderiv ℝ g z ≠ 0 :=
    reflected_level_regular hf hInt (fun _ hR hL => actual_contour_tangential_derivative M hf hR hL) ha z hz
  have hRad (z : Disk 2) (hz : ‖z‖ = 1) (_ : g z = N.c) : fderiv ℝ g z z = 0 :=
    reflected_level_radial_kernel hf ha hz
  let F := {z | g z = N.c}
  have hF : IsCompact F := reflected_level_compact hf.continuousOn ha hCenter
  let Z := diskFrontierPreimage N G.read
  let Y := F ∩ cutDisk
  have hPD : φ p = p := reflectedDisk_circle a (mem_sphere_zero_iff_norm.mp hSphere)
  have hpF : p ∈ F := by
    change f (φ p) = N.c
    rw [hPD]
    exact hp.2
  have hpY : p ∈ Y := ⟨hpF,hp.1⟩
  obtain ⟨γ,hγ,hPer,hInj,hRange,hTrans⟩ :=
    regular_level_periodic_read hg hReg hRad hF hpF
  have hpR : p ∈ range γ := hRange.symm ▸ mem_connectedComponentIn hpF
  obtain ⟨β,hβ,hβR,hβ0,hβ1,hβin⟩ :=
    circle_slice_component_arc hγ hPer hInj hTrans ⟨hpR,hSphere⟩
  have hComp : connectedComponentIn (range γ ∩ cutDisk) p = connectedComponentIn Y p := by
    apply Subset.antisymm
    · apply connectedComponentIn_mono
      intro x hx
      exact ⟨connectedComponentIn_subset F p (hRange ▸ hx.1),hx.2⟩
    · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hpY)
      intro x hx
      have he := connectedComponentIn_mono p (inter_subset_left : Y ⊆ F) hx
      exact ⟨hRange.symm ▸ he,(connectedComponentIn_subset Y p hx).2⟩
  have hYMap : MapsTo φ Y Z := fun z hz => ⟨reflectedDisk_maps ha (mem_univ z),hz.1⟩
  have hBij : BijOn φ Y Z := by
    have hB := reflectedDisk_disk_bijOn ha
    refine ⟨hYMap,hB.injOn.mono inter_subset_right,?_⟩
    intro z hz
    obtain ⟨w,hw,he⟩ := hB.surjOn hz.1
    have he' : φ w = z := he
    have hLevel : f (φ w) = N.c := by rw [he']; exact hz.2
    exact ⟨w,⟨hLevel,hw⟩,he⟩
  let k (z : Y) : Z := ⟨φ z.val,hYMap z.property⟩
  have hK : Continuous k :=
    ((reflectedDisk_smooth a).continuous.comp continuous_subtype_val).subtype_mk _
  have hKi : Injective k := fun x y h =>
    Subtype.ext (hBij.injOn x.property y.property (congrArg Subtype.val h))
  have hKs : Surjective k := by
    intro z
    obtain ⟨w,hw,he⟩ := hBij.surjOn z.property
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp (hF.inter_right isClosed_closedBall)
  let kE := Equiv.ofBijective k ⟨hKi,hKs⟩
  let kH : Y ≃ₜ Z := Continuous.homeoOfEquivCompactToT2 (f := kE) (show Continuous kE from hK)
  let pY : Y := ⟨p,hpY⟩
  have hKp : kH pY = (⟨p,hp⟩ : Z) := Subtype.ext hPD
  have hC : φ '' connectedComponentIn Y p = connectedComponentIn Z p := by
    have he := kH.image_connectedComponentIn (s := (univ : Set Y)) (mem_univ pY)
    rw [connectedComponentIn_univ,image_univ,kH.surjective.range_eq,connectedComponentIn_univ,hKp] at he
    rw [connectedComponentIn_eq_image hpY,connectedComponentIn_eq_image hp,
      image_image,← he,image_image]
    rfl
  let α := φ ∘ β
  have hαC : range α = connectedComponentIn Z p := by
    rw [show α = φ ∘ β from rfl,range_comp,hβR,hComp,hC]
  have hβD (t : unitInterval) : β t ∈ cutDisk := by
    have ht := mem_range_self t (f := β)
    rw [hβR,hComp] at ht
    exact (connectedComponentIn_subset Y p ht).2
  have hαi : Injective α := fun x y h => hβ.injective
    ((reflectedDisk_disk_bijOn ha).injOn (hβD x) (hβD y) h)
  refine ⟨α,(((reflectedDisk_smooth a).continuous.comp hβ.continuous).isClosedEmbedding hαi).isEmbedding,
    hαC,?_,?_,?_⟩
  · change reflectedDisk a (β 0) ∈ cutCircle
    rw [reflectedDisk_circle a (mem_sphere_zero_iff_norm.mp hβ0)]
    exact hβ0
  · change reflectedDisk a (β 1) ∈ cutCircle
    rw [reflectedDisk_circle a (mem_sphere_zero_iff_norm.mp hβ1)]
    exact hβ1
  · intro t h0 h1
    apply mem_ball_zero_iff.mpr
    exact (reflectedDisk_norm_lt_one_iff ha).mpr (mem_ball_zero_iff.mp (hβin t h0 h1)).ne

end Poincare4D.H1.Handle.I3C
