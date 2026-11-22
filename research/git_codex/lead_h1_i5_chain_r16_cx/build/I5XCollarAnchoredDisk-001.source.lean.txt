import I5XCollarAnchoredChart
import I5XCollarInteriorRank
import I5XCollarChartPlane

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

private def contraction_of_plane_read {X B : Set (W U)} (C : I5C.EmbeddedFrontierCircle X B) :
    (C.loop.map continuous_subtype_val).Homotopy (Path.refl C.base.val) where
  toFun z := C.map ((1-z.1.val) • I5C.circlePoint z.2 + z.1.val • I5C.circlePoint 0)
  continuous_toFun := by
    apply C.smooth.continuous.comp
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (I5C.circlePoint_continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  map_zero_left := by
    intro t
    change C.map ((1 - (0 : ℝ)) • I5C.circlePoint t + (0 : ℝ) • I5C.circlePoint 0) =
      C.map (I5C.circlePoint t)
    simp
  map_one_left := by
    intro t
    change C.map ((1 - (1 : ℝ)) • I5C.circlePoint t + (1 : ℝ) • I5C.circlePoint 0) =
      C.map (I5C.circlePoint 0)
    simp
  prop' := by
    intro t u hu
    have hread : I5C.circlePoint u = I5C.circlePoint 0 := by
      rcases (show u = 0 ∨ u = 1 from hu) with rfl | rfl
      · rfl
      · exact I5C.circlePoint_one
    change C.map ((1 - t.val) • I5C.circlePoint u + t.val • I5C.circlePoint 0) =
      C.map (I5C.circlePoint u)
    rw [hread, ← add_smul, sub_add_cancel, one_smul]

/-- A regular level chart admits a concrete marked circle with a filling in
the chart. The marked map is defined and smooth on the entire plane. -/
theorem marked_circle_in_level_chart {X B : Set (W U)} (N : NeatFrontier U X)
    (ψ : OpenPartialHomeomorph (Fin 5 → ℝ) (I5CollarInterior U))
    (i : Fin 5) {r : ℝ} (hr : 0 < r) (hsub : ball 0 r ⊆ ψ.source)
    (hB : MapsTo (Subtype.val ∘ ψ) (ball 0 r) B)
    (hψ : ContMDiffOn 𝓘(ℝ,Fin 5 → ℝ) i5CollarInteriorModel ∞ ψ ψ.source)
    (hinv : ContMDiffOn i5CollarInteriorModel 𝓘(ℝ,Fin 5 → ℝ) ∞ ψ.symm ψ.target)
    (hρ : ∀ y ∈ ψ.source, N.ρ (ψ y).val = N.c + y i) :
    ∃ C : I5MarkedRegularCircle X B,
      ∀ z, C.circle.map z ∈ B ∩ interiorStratum U := by
  obtain ⟨q,hq,hqIn,hqi,hqinj,hqrank⟩ := bounded_level_plane i hr
  let F (z : Disk 2) : I5CollarInterior U := ψ (q z)
  let f (z : Disk 2) : W U := (F z).val
  have hBall (z : Disk 2) : q z ∈ ball 0 r := hqIn (mem_univ z)
  have hSrc (z : Disk 2) : q z ∈ ψ.source := hsub (hBall z)
  have hF : ContMDiff 𝓘(ℝ,Disk 2) i5CollarInteriorModel ∞ F := by
    intro z
    exact ((hψ _ (hSrc z)).contMDiffAt (ψ.open_source.mem_nhds (hSrc z))).comp z
      hq.contMDiff.contMDiffAt
  have hf : ContMDiff 𝓘(ℝ,Disk 2) nativeModel ∞ f := i5CollarInterior_val_smooth.comp hF
  have hInt (z : Disk 2) : f z ∈ B ∩ interiorStratum U := by
    refine ⟨hB (hBall z),?_⟩
    rw [I3Middle.physical_interior_native]
    exact (F z).property
  have hLevel (z : Disk 2) : f z ∈ frontier X := by
    rw [neat_frontier_eq N]
    change N.ρ (ψ (q z)).val = N.c
    rw [hρ _ (hSrc z),hqi z,add_zero]
  have hInj : InjOn f (sphere 0 1) := by
    intro z hz w hw he
    exact hqinj hz hw (ψ.injOn (hSrc z) (hSrc w) (Subtype.ext he))
  have hF_rank (z : Disk 2) (hz : z ∈ sphere 0 1) :
      Injective (mfderiv 𝓘(ℝ,Disk 2) i5CollarInteriorModel F z) := by
    have htarget := ψ.map_source (hSrc z)
    have hd := ((hinv _ htarget).contMDiffAt (ψ.open_target.mem_nhds htarget)).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hcomp := mfderiv_comp z hd (hF.mdifferentiableAt (by simp) (x := z))
    have hcompEq : ψ.symm ∘ F = q := funext fun w => ψ.left_inv (hSrc w)
    rw [hcompEq,mfderiv_eq_fderiv] at hcomp
    intro v w heq
    apply hqrank z hz
    have hv := congrArg (fun T : Disk 2 →L[ℝ] (Fin 5 → ℝ) => T v) hcomp
    have hw := congrArg (fun T : Disk 2 →L[ℝ] (Fin 5 → ℝ) => T w) hcomp
    exact hv.trans ((congrArg (mfderiv i5CollarInteriorModel 𝓘(ℝ,Fin 5 → ℝ) ψ.symm (F z))
      heq).trans hw.symm)
  refine ⟨{
    circle := {
      map := f
      smooth := hf
      injOn := hInj
      in_frontier := by rintro _ ⟨z,_,rfl⟩; exact hLevel z
      in_band := by rintro _ ⟨z,_,rfl⟩; exact (hInt z).1
      in_interior := by rintro _ ⟨z,_,rfl⟩; exact (hInt z).2 }
    tangent := ?_ },hInt⟩
  intro z hz v hv hv0
  have hcomp := mfderiv_comp z
    (i5CollarInterior_val_smooth.mdifferentiableAt (by simp) (x := F z))
    (hF.mdifferentiableAt (by simp) (x := z))
  have hp := (i5CollarInterior_val_rank (F z)).comp (hF_rank z hz)
  apply hp
  have hx := congrArg (fun T : Disk 2 →L[ℝ] DGP.nativeCoords => T v) hcomp
  have hy := congrArg (fun T : Disk 2 →L[ℝ] DGP.nativeCoords => T 0) hcomp
  exact hx.symm.trans (hv0.trans ((map_zero _).symm.trans hy))

/-- The collar construction produces an actual full-rank radial disk on the
first positive anchored frontier, with its shell in the actual band. -/
theorem anchored_i5_radial_disk_witness (R : OriginalRealization U) :
    let S := H1F.anchoredOriginalRealization R
    let X := originalTail S 4
    let N := originalNeat S 4
    ∃ (b : ℕ) (_ : 4 ≤ b) (C : I5MarkedRegularCircle X (band S 0 b))
      (Q : DGP.AdmittedDisk N (band S 0 b) (band S 0 b ∩ interiorStratum U) (Disk 2)),
      EqOn Q.seed C.circle.map (sphere 0 1) ∧
      ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ Q.seed {z | Q.r < ‖z‖} ∧
      ∀ z ∈ sphere (0 : Disk 2) 1, fderiv ℝ (N.ρ ∘ Q.seed) z z ≠ 0 := by
  let S := H1F.anchoredOriginalRealization R
  let N := originalNeat S 4
  obtain ⟨b,x,ψ,i,r,hb,hx,hr,hsub,hψ0,hB,hψ,hinv,hρ⟩ :=
    anchored_i5_interior_level_chart R
  obtain ⟨C,hAll⟩ := marked_circle_in_level_chart N ψ i hr hsub hB hψ hinv hρ
  let O := band S 0 b ∩ interiorStratum U
  have hO : IsOpen O := (isOpen_band S 0 b).inter DGP.interior_open
  have hCO : C.circle.map '' sphere 0 1 ⊆ O := by rintro _ ⟨z,_,rfl⟩; exact hAll z
  let F := contraction_of_plane_read C.circle
  have hF (z : unitInterval × unitInterval) : F z ∈ O := hAll _
  obtain ⟨Q,_,hbd,hs,hrank⟩ := marked_circle_seed_with_radial N C hO subset_rfl hCO F hF
  exact ⟨b,hb,C,Q,hbd,hs,hrank⟩

end Poincare4D.H1.Handle.I5X
