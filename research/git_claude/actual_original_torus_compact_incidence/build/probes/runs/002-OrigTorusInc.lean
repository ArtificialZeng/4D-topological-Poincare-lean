import OrigTorusIncTarget
import OriginalDiskIncidenceMain

/-! # CL-RESUME-ORIGINAL-TORUS-COMPACT-INCIDENCE: the proof

1. **The whole torus lies in the marked chart source.** `unitTorus ⊆ annulus (collarWidth / 2) = markPE.source`, and
   `markFwd_wSrc` puts its `markFwd` image in the source of the composed `lChartDiffeo`. So `ieMarkedChart` is
   continuous on `unitTorus`.
2. **Compact and closed.** `unitTorus = sphere 0 1 ×ˢ sphere 0 1` is compact, so its image `E` is compact, hence closed
   (`ieSet` is `T2`).
3. **Any `F` with the gluing identity is root's `f` on `K`.** `originalDiskGluing` is a quotient map, hence surjective
   (`originalDiskSourceTarget_holds`). So `F ∘ ↑ = f` for the `f` of `originalDiskIncidenceTarget_holds`, and the FULL
   `OriginalSingleTorusIncidence`, with parameter uniqueness, transfers.
4. **Pointwise characterisation and compact-open controls.** `F z ∈ E ↔ z = z0` on `K` comes from the incidence.
   - `K \ V` is a closed subset of the compact `closedBall`.
   - `Eᶜ` is open.
   - `F` maps `K \ V` into `Eᶜ`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalTorusCompactIncidence
open Set Metric Function Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (truncC3Map)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualThirdCoreTrack
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing originalHit)

theorem unitTorus_eq : unitTorus = sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 := by
  ext p
  simp [unitTorus, mem_sphere_zero_iff_norm]

theorem isCompact_unitTorus : IsCompact unitTorus := by
  rw [unitTorus_eq]
  exact (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)

/-- **The WHOLE marked torus lies in the source of the marked chart.** -/
theorem unitTorus_subset_source (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1)
    (k : Fin (T.kinkCount 1 v)) :
    letI := lChartedSpace (ieFamily T v)
    unitTorus ⊆ (ieMarkedChart T v hT k).toPartialEquiv.source := by
  letI := lChartedSpace (ieFamily T v)
  intro p hp
  have hw : 0 < TorusNeighborhood.collarWidth / 2 := by
    have := TorusNeighborhood.collarWidth_pos
    linarith
  have hann : p ∈ annulus (TorusNeighborhood.collarWidth / 2) := by
    refine ⟨?_, ?_⟩
    · rw [hp.1, sub_self, abs_zero]; exact hw
    · rw [hp.2, sub_self, abs_zero]; exact hw
  refine ⟨hann, ?_⟩
  change markFwd _ _ p ∈
    (lChartDiffeo (ieFamily T v) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT k)))))).toPartialEquiv.source
  rw [lChartDiffeo_source]
  exact markFwd_wSrc T v hT k hann

/-- The whole marked torus image is compact. -/
theorem isCompact_torusImage (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1)
    (k : Fin (T.kinkCount 1 v)) :
    letI := lChartedSpace (ieFamily T v)
    IsCompact ((ieMarkedChart T v hT k).toPartialEquiv '' unitTorus) := by
  letI := lChartedSpace (ieFamily T v)
  exact isCompact_unitTorus.image_of_continuousOn
    ((ieMarkedChart T v hT k).contMDiffOn_toFun.continuousOn.mono (unitTorus_subset_source T hT v k))

/-- **The frozen target holds.** -/
theorem torusCompactIncidenceTarget_holds : torusCompactIncidenceTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  have hcomp := isCompact_torusImage T hT (T.children 1 w).1 (T.children 1 w).2
  have hclosed : IsClosed ((ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv '' unitTorus) :=
    hcomp.isClosed
  refine ⟨hcomp, hclosed, (originalDiskGluing T w (originalHit T w)).2, ?_⟩
  intro F hF
  -- root's original disk map with the ORIGINAL unique torus incidence
  obtain ⟨f, -, hglue, -, hinc⟩ := ActualOriginalC3TransverseAssembly.originalDiskIncidenceTarget_holds T hT w
  have hsurj : Surjective (originalDiskGluing T w) :=
    (ActualOriginalC3TransverseAssembly.originalDiskSourceTarget_holds T w).1.surjective
  -- any `F` with the gluing identity IS that map on the closed disk
  have hFf : (fun y : OriginalExpandedDisk T w => F (y : ℂ)) = f := by
    funext y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hF x, hglue x]
  have hincF : OriginalSingleTorusIncidence (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
      (crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1
      (-(crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).2)
      (fun y : OriginalExpandedDisk T w => F (y : ℂ)) (originalDiskGluing T w (originalHit T w)) := by
    rw [hFf]; exact hinc
  have hiff : ∀ z ∈ (OriginalExpandedDisk T w : Set ℂ),
      F z ∈ (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv '' unitTorus ↔
        z = (originalDiskGluing T w (originalHit T w) : ℂ) := by
    intro z hz
    constructor
    · rintro ⟨p, hp, hpz⟩
      have h := (hincF.2 p hp.1 hp.2 ⟨z, hz⟩ hpz).2
      exact congrArg Subtype.val h
    · intro hz0
      subst hz0
      refine ⟨((crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1 : ℂ),
        -(((-(crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).2 : Circle)) : ℂ)), ?_, ?_⟩
      · refine ⟨Circle.norm_coe _, ?_⟩
        rw [norm_neg]; exact Circle.norm_coe _
      · exact hincF.1.symm
  refine ⟨hiff, hincF, fun V hV hz0 => ⟨?_, hclosed.isOpen_compl, ?_⟩⟩
  · exact (isCompact_closedBall _ _).diff hV
  · rintro z ⟨hzK, hzV⟩ hE
    exact hzV ((hiff z hzK).mp hE ▸ hz0)

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem torusCompactIncidence_exact : torusCompactIncidenceTarget :=
  torusCompactIncidenceExactRaw torusCompactIncidenceTarget_holds

end Poincare4D.ActualOriginalTorusCompactIncidence
#print axioms Poincare4D.ActualOriginalTorusCompactIncidence.torusCompactIncidenceTarget_holds
