import H2NChamberPieceR2

/-! T4(b), pushed raw chambers (layer 2): exact bevel-side height read and smooth
axis-built bevel vertical & inward-side vector fields on `yChamber` and `qChamber`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem ySpec_bevel_cross (O : AnchoredOutput seed) (i : ℕ) :
    sameMark O i ((ySpec O i).lowerEnd,(ySpec O i).upperCut) = false ∧
    sameMark O i (!(ySpec O i).lowerEnd,(ySpec O i).lowerCut) = false := by
  dsimp only [ySpec,yLowerEnd,sameMark,endSide]
  cases h : lowerSide (canonicalWindows O) i <;> simp

theorem qSpec_bevel_cross (O : AnchoredOutput seed) (i : ℕ) :
    sameMark O i ((qSpec O i).lowerEnd,(qSpec O i).upperCut) = false ∧
    sameMark O i (!(qSpec O i).lowerEnd,(qSpec O i).lowerCut) = false := by
  dsimp only [qSpec,yLowerEnd,sameMark,endSide]
  cases h : lowerSide (canonicalWindows O) i <;> simp

/-- Exact bevel-side read for a `sideBandOfBox` under `rawMotionAt O i`. -/
theorem rawMotionAt_sideBand_read (O : AnchoredOutput seed) (i : ℕ)
    (j : Bool × CutRole) (hn : 0 < cutIndex O i j.2) (hcross : sameMark O i j = false)
    (capLower : Bool) {S : Set (W U)}
    (hS : ∀ x ∈ chosenClearance O i j, ridgeDepth O i j.1 x = 0 →
      (if capLower then (chosenBox O i j hn).depths.cut x ≤ 0 else 0 ≤ (chosenBox O i j hn).depths.cut x) → x ∈ S)
    {y : W U} (hy : y ∈ (sideBandOfBox (chosenBox O i j hn) (chosenClearance_spec O i j).2.2 capLower hS).mark.side) :
    let B := chosenBox O i j hn
    let x := (rawMotionAt O i).finish y
    x ∈ B.localBox.region ∧
    bevelHeightSum capLower (B.depths.cut x,ridgeDepth O i j.1 x) = B.radius ∧
    bevelHeight capLower (B.depths.cut x,ridgeDepth O i j.1 x) =
      (((sideBandOfBox B (chosenClearance_spec O i j).2.2 capLower hS).mark.side_chart ⟨y,hy⟩).2 : ℝ) := by
  dsimp only
  let B := chosenBox O i j hn
  let hC := (chosenClearance_spec O i j).2.2
  let M := sideBandOfBox B hC capLower hS
  let K := ridgeAt O i j
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (ridgeAt_compact O i j)
  let l := bevelLine capLower B.radius
  have hl : ∀ t, l t ∈ depthBox B.scale := bevelLine_inBox capLower B.radius_pos (by linarith [B.radius_pos,B.radius_small])
  let e := stripParam B.localBox l hl
  have hi : Injective e := stripParam_injective B.localBox l hl (bevelLine_injective capLower B.radius_pos)
  obtain ⟨q,rfl⟩ := hy
  have hreg : e q ∈ B.localBox.region := stripParam_region B.localBox l hl q
  have hcl : e q ∈ chosenClearance O i j := B.source_within hreg
  have hx_eq : (rawMotionAt O i).finish (e q) = (rawPatch O i j).finish (e q) := by
    have h1 : (rawMotionAt O i).finish (e q) ∈ ((rawMotionAt O i).finish '' {e q}) ∩ chosenClearance O i j := by
      refine ⟨mem_image_of_mem _ rfl,?_⟩
      have h2 := rawMotionAt_image O i j {e q}
      have hp : (rawPatch O i j).finish (e q) ∈ chosenClearance O i j := by
        rw [rawPatch_of_positive O i j hn]
        exact B.source_within ((B.chartMotion.paste_mem_source_iff 1 (e q)).2 hreg)
      have h3 : (rawPatch O i j).finish (e q) ∈ ((rawPatch O i j).finish '' {e q}) ∩ chosenClearance O i j :=
        ⟨mem_image_of_mem _ rfl,hp⟩
      rw [← h2] at h3; obtain ⟨⟨_,rfl,he⟩,hc⟩ := h3; exact he ▸ hc
    rw [rawMotionAt_image O i j {e q}] at h1
    obtain ⟨⟨_,rfl,he⟩,_⟩ := h1; exact he.symm
  rw [hx_eq,rawPatch_of_positive O i j hn]
  have hx_reg : (B.motion hC).finish (e q) ∈ B.localBox.region :=
    (B.chartMotion.paste_mem_source_iff 1 (e q)).2 hreg
  have hread : (B.depths.cut ((B.motion hC).finish (e q)),ridgeDepth O i j.1 ((B.motion hC).finish (e q))) =
      (profileFor O i j B.radius_pos).change (1,l q.2) := by
    have h1 := profileLift_read B.localBox (ridgeAt_compact O i j) B.radius_small
      (profileFor O i j B.radius_pos) 1 hreg
    rwa [stripParam_read B.localBox l hl q] at h1
  have hprof : (profileFor O i j B.radius_pos).change (1,l q.2) =
      Prod.swap (pairedBevel B.radius (1,Prod.swap (l q.2))) := by
    simp [profileFor,hcross,swapProfile,conjProfile,bevelProfile,swapPlane]
  rw [hprof] at hread
  have hbm := bevel_moved_height capLower B.radius_pos q.2
  have hsc : (((M.mark.side_chart ⟨e q,mem_range_self q⟩).2 : ℝ)) = (q.2 : ℝ) := by
    change ((bandChart e hi ⟨e q,mem_range_self q⟩).2 : ℝ) = (q.2 : ℝ)
    rw [bandChart_read]
  rw [hread,hsc]; exact ⟨hx_reg,hbm.1,hbm.2⟩

/-- Smooth bevel vertical vector field built directly from `B.cutAxis` and `B.endAxis`:
preserves `bevelHeightSum` (`d(S)(V) = 0`) and descends `bevelHeight` at unit rate (`d(h)(V) = -1`). -/
def bevelVertField {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C : Set (W U)}
    (B : ActualRidgeBox O i j C) (capLower : Bool) : NativeField U :=
  let S : W U → ℝ := fun x => bevelHeightSum capLower (B.depths.cut x,ridgeDepth O i j.1 x)
  if capLower then fun x => (-S x) • B.endAxis x + (-S x) • B.cutAxis x
  else fun x => (-S x) • B.cutAxis x + (S x) • B.endAxis x

theorem bevelVertField_smooth {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C : Set (W U)}
    (B : ActualRidgeBox O i j C) (capLower : Bool) :
    ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,bevelVertField B capLower x⟩ : TangentBundle nativeModel (W U))) := by
  let sC : ContMDiffSection nativeModel ShellE ∞ (TangentSpace nativeModel) := ⟨B.cutAxis,B.cutAxis_smooth⟩
  let sE : ContMDiffSection nativeModel ShellE ∞ (TangentSpace nativeModel) := ⟨B.endAxis,B.endAxis_smooth⟩
  have hS : ContMDiff nativeModel 𝓘(ℝ) ∞ (fun x => bevelHeightSum capLower (B.depths.cut x,ridgeDepth O i j.1 x)) := by
    cases capLower
    · exact (ridgeDepth_smooth O i j.1).add B.depths.smooth
    · exact (ridgeDepth_smooth O i j.1).sub B.depths.smooth
  let fS : ContMDiffMap nativeModel 𝓘(ℝ) (W U) ℝ ∞ := ⟨_,hS⟩
  let fN : ContMDiffMap nativeModel 𝓘(ℝ) (W U) ℝ ∞ := ⟨_,hS.neg⟩
  cases capLower
  · exact (fN • sC + fS • sE).contMDiff
  · exact (fN • sE + fN • sC).contMDiff

theorem bevelVertField_derivs {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C : Set (W U)}
    (B : ActualRidgeBox O i j C) (capLower : Bool) {x : W U} (hx : x ∈ B.boxContainer)
    (hS : bevelHeightSum capLower (B.depths.cut x,ridgeDepth O i j.1 x) ≠ 0) :
    mvfderiv nativeModel (fun y => bevelHeightSum capLower (B.depths.cut y,ridgeDepth O i j.1 y)) x
      (bevelVertField B capLower x) = 0 ∧
    mvfderiv nativeModel (fun y => bevelHeight capLower (B.depths.cut y,ridgeDepth O i j.1 y)) x
      (bevelVertField B capLower x) = -1 := by
  let f := B.depths.cut; let g := ridgeDepth O i j.1
  let s := fun y => bevelHeightSum capLower (f y,g y)
  have hf := (B.depths.smooth x).mdifferentiableAt (by simp)
  have hg := (ridgeDepth_smooth O i j.1 x).mdifferentiableAt (by simp)
  have hc := B.cutAxis_read x hx; have he := B.endAxis_read x hx
  have hcf : mvfderiv nativeModel f x (B.cutAxis x) = 1 := hc.1
  have hcg : mvfderiv nativeModel g x (B.cutAxis x) = 0 := hc.2
  have hef : mvfderiv nativeModel f x (B.endAxis x) = 0 := he.1
  have heg : mvfderiv nativeModel g x (B.endAxis x) = 1 := he.2
  cases capLower with
  | true =>
    have hs_eq : s = fun y => g y - f y := rfl
    have hh_eq : (fun y => bevelHeight true (f y,g y)) = fun y => g y / s y := rfl
    have hds : mvfderiv nativeModel s x = mvfderiv nativeModel g x - mvfderiv nativeModel f x := by
      rw [hs_eq]; exact (hg.hasMFDerivAt.sub hf.hasMFDerivAt).mfderiv
    have hdsV : mvfderiv nativeModel s x (bevelVertField B true x) = 0 := by
      rw [hds]; simp [bevelVertField,s,hcf,hcg,hef,heg]
    have hdgV : mvfderiv nativeModel g x (bevelVertField B true x) = -(s x) := by
      simp [bevelVertField,s,hcg,heg]
    have hhs : HasMFDerivAt nativeModel 𝓘(ℝ) (fun y => g y / s y) x
        (((s x) • mvfderiv nativeModel g x - (g x) • mvfderiv nativeModel s x) / (s x ^ 2)) := by
      simpa [div_eq_inv_mul,smul_sub,smul_smul] using
        (hg.hasMFDerivAt.div (hg.hasMFDerivAt.sub hf.hasMFDerivAt) hS)
    refine ⟨hdsV,?_⟩
    rw [hh_eq,hhs.mfderiv]
    simp only [ContinuousLinearMap.div_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hdgV,hdsV,mul_zero,sub_zero]
    field_simp [hS]
  | false =>
    have hs_eq : s = fun y => g y + f y := rfl
    have hh_eq : (fun y => bevelHeight false (f y,g y)) = fun y => f y / s y := rfl
    have hds : mvfderiv nativeModel s x = mvfderiv nativeModel g x + mvfderiv nativeModel f x := by
      rw [hs_eq]; exact (hg.hasMFDerivAt.add hf.hasMFDerivAt).mfderiv
    have hdsV : mvfderiv nativeModel s x (bevelVertField B false x) = 0 := by
      rw [hds]; simp [bevelVertField,s,hcf,hcg,hef,heg]
    have hdfV : mvfderiv nativeModel f x (bevelVertField B false x) = -(s x) := by
      simp [bevelVertField,s,hcf,hef]
    have hhs : HasMFDerivAt nativeModel 𝓘(ℝ) (fun y => f y / s y) x
        (((s x) • mvfderiv nativeModel f x - (f x) • mvfderiv nativeModel s x) / (s x ^ 2)) := by
      simpa [div_eq_inv_mul,smul_sub,smul_smul] using
        (hf.hasMFDerivAt.div (hg.hasMFDerivAt.add hf.hasMFDerivAt) hS)
    refine ⟨hdsV,?_⟩
    rw [hh_eq,hhs.mfderiv]
    simp only [ContinuousLinearMap.div_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hdfV,hdsV,mul_zero,sub_zero]
    field_simp [hS]

end Poincare4D.H2N
