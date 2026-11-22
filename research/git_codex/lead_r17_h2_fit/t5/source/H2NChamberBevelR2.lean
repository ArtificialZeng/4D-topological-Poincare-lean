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
      rw [hds]; simp [bevelVertField,hcf,hcg,hef,heg]
    have hdgV : mvfderiv nativeModel g x (bevelVertField B true x) = -(s x) := by
      change mvfderiv nativeModel g x ((-s x) • B.endAxis x + (-s x) • B.cutAxis x) = -(s x)
      simp [hcg,heg]
    have hhs := hg.hasMFDerivAt.div (hg.hasMFDerivAt.sub hf.hasMFDerivAt) hS
    refine ⟨hdsV,?_⟩
    change mvfderiv nativeModel (fun y => g y / (g y - f y)) x (bevelVertField B true x) = -1
    rw [show (fun y => g y / (g y - f y)) = g / (g - f) from rfl,mvfderiv,hhs.mfderiv]
    change (1 / s x) * mvfderiv nativeModel g x (bevelVertField B true x) -
      (g x / (s x) ^ 2) * (mvfderiv nativeModel g x (bevelVertField B true x) -
        mvfderiv nativeModel f x (bevelVertField B true x)) = -1
    have hsub : mvfderiv nativeModel g x (bevelVertField B true x) -
        mvfderiv nativeModel f x (bevelVertField B true x) = 0 := by
      simpa [hds] using hdsV
    have hS' : s x ≠ 0 := hS
    rw [hsub,hdgV,mul_zero,sub_zero]; field_simp [hS']
  | false =>
    have hs_eq : s = fun y => g y + f y := rfl
    have hh_eq : (fun y => bevelHeight false (f y,g y)) = fun y => f y / s y := rfl
    have hds : mvfderiv nativeModel s x = mvfderiv nativeModel g x + mvfderiv nativeModel f x := by
      rw [hs_eq]; exact (hg.hasMFDerivAt.add hf.hasMFDerivAt).mfderiv
    have hdsV : mvfderiv nativeModel s x (bevelVertField B false x) = 0 := by
      rw [hds]; simp [bevelVertField,hcf,hcg,hef,heg]
    have hdfV : mvfderiv nativeModel f x (bevelVertField B false x) = -(s x) := by
      change mvfderiv nativeModel f x ((-s x) • B.cutAxis x + (s x) • B.endAxis x) = -(s x)
      simp [hcf,hef]
    have hhs := hf.hasMFDerivAt.div (hg.hasMFDerivAt.add hf.hasMFDerivAt) hS
    refine ⟨hdsV,?_⟩
    change mvfderiv nativeModel (fun y => f y / (g y + f y)) x (bevelVertField B false x) = -1
    rw [show (fun y => f y / (g y + f y)) = f / (g + f) from rfl,mvfderiv,hhs.mfderiv]
    change (1 / s x) * mvfderiv nativeModel f x (bevelVertField B false x) -
      (f x / (s x) ^ 2) * (mvfderiv nativeModel g x (bevelVertField B false x) +
        mvfderiv nativeModel f x (bevelVertField B false x)) = -1
    have hadd : mvfderiv nativeModel g x (bevelVertField B false x) +
        mvfderiv nativeModel f x (bevelVertField B false x) = 0 := by
      simpa [hds] using hdsV
    have hS' : s x ≠ 0 := hS
    rw [hadd,hdfV,mul_zero,sub_zero]; field_simp [hS']

/-- Globally smooth radial bevel-collar field `f • cutAxis + g • endAxis`:
preserves both bevel face hyperplanes (`df = f`, `dg = g`), expands `bevelHeightSum`
exponentially (`dS = S`), and preserves `bevelHeight` (`dh = 0`). -/
def bevelSideField {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C : Set (W U)}
    (B : ActualRidgeBox O i j C) : NativeField U :=
  fun x => (B.depths.cut x) • B.cutAxis x + (ridgeDepth O i j.1 x) • B.endAxis x

theorem bevelSideField_smooth {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C : Set (W U)}
    (B : ActualRidgeBox O i j C) :
    ContMDiff nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,bevelSideField B x⟩ : TangentBundle nativeModel (W U))) := by
  let sC : ContMDiffSection nativeModel ShellE ∞ (TangentSpace nativeModel) := ⟨B.cutAxis,B.cutAxis_smooth⟩
  let sE : ContMDiffSection nativeModel ShellE ∞ (TangentSpace nativeModel) := ⟨B.endAxis,B.endAxis_smooth⟩
  let ff : ContMDiffMap nativeModel 𝓘(ℝ) (W U) ℝ ∞ := ⟨B.depths.cut,B.depths.smooth⟩
  let fg : ContMDiffMap nativeModel 𝓘(ℝ) (W U) ℝ ∞ := ⟨ridgeDepth O i j.1,ridgeDepth_smooth O i j.1⟩
  exact (ff • sC + fg • sE).contMDiff

theorem bevelSideField_derivs {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C : Set (W U)}
    (B : ActualRidgeBox O i j C) (capLower : Bool) {x : W U} (hx : x ∈ B.boxContainer) :
    mvfderiv nativeModel B.depths.cut x (bevelSideField B x) = B.depths.cut x ∧
    mvfderiv nativeModel (ridgeDepth O i j.1) x (bevelSideField B x) = ridgeDepth O i j.1 x ∧
    mvfderiv nativeModel (fun y => bevelHeightSum capLower (B.depths.cut y,ridgeDepth O i j.1 y)) x
      (bevelSideField B x) = bevelHeightSum capLower (B.depths.cut x,ridgeDepth O i j.1 x) := by
  let f := B.depths.cut; let g := ridgeDepth O i j.1
  have hf := (B.depths.smooth x).mdifferentiableAt (by simp)
  have hg := (ridgeDepth_smooth O i j.1 x).mdifferentiableAt (by simp)
  have hc := B.cutAxis_read x hx; have he := B.endAxis_read x hx
  have hcf : mvfderiv nativeModel f x (B.cutAxis x) = 1 := hc.1
  have hcg : mvfderiv nativeModel g x (B.cutAxis x) = 0 := hc.2
  have hef : mvfderiv nativeModel f x (B.endAxis x) = 0 := he.1
  have heg : mvfderiv nativeModel g x (B.endAxis x) = 1 := he.2
  have hdf : mvfderiv nativeModel f x (bevelSideField B x) = f x := by simp [bevelSideField,hcf,hef,f]
  have hdg : mvfderiv nativeModel g x (bevelSideField B x) = g x := by simp [bevelSideField,hcg,heg,g]
  refine ⟨hdf,hdg,?_⟩
  cases capLower with
  | true =>
    have hds := (hg.hasMFDerivAt.sub hf.hasMFDerivAt).mfderiv
    change mvfderiv nativeModel (fun y => g y - f y) x (bevelSideField B x) = g x - f x
    rw [show (fun y => g y - f y) = g - f from rfl,mvfderiv,hds]
    change mvfderiv nativeModel g x (bevelSideField B x) - mvfderiv nativeModel f x (bevelSideField B x) = g x - f x
    rw [hdg,hdf]
  | false =>
    have hds := (hg.hasMFDerivAt.add hf.hasMFDerivAt).mfderiv
    change mvfderiv nativeModel (fun y => g y + f y) x (bevelSideField B x) = g x + f x
    rw [show (fun y => g y + f y) = g + f from rfl,mvfderiv,hds]
    change mvfderiv nativeModel g x (bevelSideField B x) + mvfderiv nativeModel f x (bevelSideField B x) = g x + f x
    rw [hdg,hdf]

/-- Explicit non-vacuity of the index-zero Q⁺ bevel on `qChamber O 0`: both bevel
endpoints (`height = 0` on `lower`, `height = 1` on `upper`) and an interior bevel
side point (`height = 1/2` off `lower ∪ upper`) are inhabited inside the chosen
`(false, .middle)` bevel box. -/
theorem qChamber_zero_bevel_nonempty (O : AnchoredOutput seed) :
    let j : Bool × CutRole := (false,.middle)
    let J := chosenBox O 0 j (joint_zero_middle_positive O)
    (∃ x ∈ (qChamber O 0).side ∩ (qChamber O 0).lower,
      x ∈ J.localBox.region ∧ (J.depths.cut x,ridgeDepth O 0 j.1 x) = (0,J.radius)) ∧
    (∃ x ∈ (qChamber O 0).side ∩ (qChamber O 0).upper,
      x ∈ J.localBox.region ∧ (J.depths.cut x,ridgeDepth O 0 j.1 x) = (J.radius,0)) ∧
    (∃ x ∈ (qChamber O 0).side \ ((qChamber O 0).lower ∪ (qChamber O 0).upper),
      x ∈ J.localBox.region ∧ bevelHeightSum false (J.depths.cut x,ridgeDepth O 0 j.1 x) = J.radius ∧
      bevelHeight false (J.depths.cut x,ridgeDepth O 0 j.1 x) = 1/2) := by
  dsimp only
  let j : Bool × CutRole := (false,.middle)
  have hn := joint_zero_middle_positive O
  let J := chosenBox O 0 j hn
  have hle : (!(qSpec O 0).lowerEnd) = false := by
    have hzero := first_zero_of_e1R2 (canonical_selection O)
    have hs : lowerSide (canonicalWindows O) 0 = .bottom := by rw [lowerSide,hzero]; decide
    simp [qSpec,yLowerEnd,hs]
  have hcross : sameMark O 0 j = false := joint_zero_middle_cross O
  have hM_core : ∀ b : Bool, b = false → (!(qSpec O 0).lowerEnd) = b →
      let j' : Bool × CutRole := (b,.middle)
      let J' := chosenBox O 0 j' hn
      (∃ x ∈ (qChamber O 0).side ∩ (qChamber O 0).lower,
        x ∈ J'.localBox.region ∧ (J'.depths.cut x,ridgeDepth O 0 j'.1 x) = (0,J'.radius)) ∧
      (∃ x ∈ (qChamber O 0).side ∩ (qChamber O 0).upper,
        x ∈ J'.localBox.region ∧ (J'.depths.cut x,ridgeDepth O 0 j'.1 x) = (J'.radius,0)) ∧
      (∃ x ∈ (qChamber O 0).side \ ((qChamber O 0).lower ∪ (qChamber O 0).upper),
        x ∈ J'.localBox.region ∧ bevelHeightSum false (J'.depths.cut x,ridgeDepth O 0 j'.1 x) = J'.radius ∧
        bevelHeight false (J'.depths.cut x,ridgeDepth O 0 j'.1 x) = 1/2) := by
    rintro b rfl hbe
    dsimp only
    let hC := (chosenClearance_spec O 0 j).2.2
    let hS : ∀ x ∈ chosenClearance O 0 j, ridgeDepth O 0 j.1 x = 0 →
        (if false then J.depths.cut x ≤ 0 else 0 ≤ J.depths.cut x) → x ∈ (qSpec O 0).carrier :=
      fun x hx hg hf => (rawYQZ_read J.depths hC hx).2.1.2 ⟨hg.ge,by simpa using hf⟩
    let M := sideBandOfBox J hC false hS
    have hM_side : (qSpec O 0).highBand.mark.side = M.mark.side := by
      have aux : ∀ (b : Bool) (hb : b = false)
          (hS' : ∀ x ∈ chosenClearance O 0 (b,.middle), ridgeDepth O 0 b x = 0 →
            (if false then (chosenBox O 0 (b,.middle) hn).depths.cut x ≤ 0 else 0 ≤ (chosenBox O 0 (b,.middle) hn).depths.cut x) →
            x ∈ (qSpec O 0).carrier),
          (sideBandOfBox (chosenBox O 0 (b,.middle) hn) (chosenClearance_spec O 0 (b,.middle)).2.2 false hS').mark.side =
          M.mark.side := by rintro b rfl _; rfl
      dsimp only [ChamberSpec.highBand,qSpec]; rw [dite_eq_left hn]
      exact aux (!(qSpec O 0).lowerEnd) hbe _
    have hM_crop : (qSpec O 0).highBand.crop = M.crop := by
      have aux : ∀ (b : Bool) (hb : b = false)
          (hS' : ∀ x ∈ chosenClearance O 0 (b,.middle), ridgeDepth O 0 b x = 0 →
            (if false then (chosenBox O 0 (b,.middle) hn).depths.cut x ≤ 0 else 0 ≤ (chosenBox O 0 (b,.middle) hn).depths.cut x) →
            x ∈ (qSpec O 0).carrier),
          (sideBandOfBox (chosenBox O 0 (b,.middle) hn) (chosenClearance_spec O 0 (b,.middle)).2.2 false hS').crop =
          M.crop := by rintro b rfl _; rfl
      dsimp only [ChamberSpec.highBand,qSpec]; rw [dite_eq_left hn]
      exact aux (!(qSpec O 0).lowerEnd) hbe _
    let K := ridgeAt O 0 j
    let : CompactSpace K := isCompact_iff_compactSpace.mp (ridgeAt_compact O 0 j)
    let l := bevelLine false J.radius
    have hl : ∀ t, l t ∈ depthBox J.scale := bevelLine_inBox false J.radius_pos (by linarith [J.radius_pos,J.radius_small])
    let e := stripParam J.localBox l hl
    obtain ⟨k0,hk0⟩ := ridgeAt_nonempty O 0 j hn
    have hpt (t : unitInterval) :
        let y := e ((⟨k0,hk0⟩ : K),t)
        let x := (rawMotionAt O 0).finish y
        x ∈ (qChamber O 0).side ∧ x ∈ J.localBox.region ∧
        bevelHeightSum false (J.depths.cut x,ridgeDepth O 0 j.1 x) = J.radius ∧
        bevelHeight false (J.depths.cut x,ridgeDepth O 0 j.1 x) = (t : ℝ) ∧
        (x ∈ (qChamber O 0).lower ↔ t = 0) ∧ (x ∈ (qChamber O 0).upper ↔ t = 1) := by
      intro y x
      have hyM : y ∈ M.mark.side := mem_range_self ((⟨k0,hk0⟩ : K),t)
      have hread := rawMotionAt_sideBand_read O 0 j hn hcross false hS hyM
      have hsc : ((M.mark.side_chart ⟨y,hyM⟩).2 : ℝ) = (t : ℝ) :=
        congrArg Subtype.val (bandChart_read e (stripParam_injective J.localBox l hl (bevelLine_injective false J.radius_pos))
          ((⟨k0,hk0⟩ : K),t))
      have hySide : y ∈ (qSpec O 0).rawMarking.side := by
        change y ∈ (qSpec O 0).lowBand.mark.side ∪ (qSpec O 0).highBand.mark.side
        right; rwa [hM_side]
      have hxSide : x ∈ (qChamber O 0).side := mem_image_of_mem _ hySide
      have hLow : x ∈ (qChamber O 0).lower ↔ t = 0 := by
        have h1 : x ∈ (qChamber O 0).lower ↔ y ∈ (qSpec O 0).lowerFace :=
          ⟨fun ⟨z,hz,he⟩ => (rawMotionAt O 0).injective 1 he ▸ hz,mem_image_of_mem _⟩
        rw [h1]
        have hyC : y ∈ M.mark.carrier := M.side_eq ▸ hyM
        have hcap : y ∉ capAt O 0 (qSpec O 0).lowerEnd (qSpec O 0).carrier := by
          have hc0 : y ∈ capAt O 0 false (qSpec O 0).carrier := M.carrier_in hyC
          have hle' : (qSpec O 0).lowerEnd = true := by cases h : (qSpec O 0).lowerEnd <;> simp [h] at hbe ⊢
          rw [hle']; exact fun h => disjoint_left.1 (capAt_opposite O 0 true _ _) h hc0
        have h2 : y ∈ (qSpec O 0).lowerFace ↔ y ∈ rawCut O 0 .middle := by
          change y ∈ rawCut O 0 .middle ∪ (capAt O 0 (qSpec O 0).lowerEnd _ \ _) ↔ _
          exact or_iff_left fun h => hcap h.1
        rw [h2,M.cut_end y hyC]
        change y ∈ M.mark.lower ↔ t = 0
        rw [M.mark.side_lower ⟨y,hyM⟩]
        constructor
        · intro ht; exact Subtype.ext (by rw [← hsc,ht])
        · intro ht; exact Subtype.ext (by rw [hsc,ht])
      have hHigh : x ∈ (qChamber O 0).upper ↔ t = 1 := by
        have h1 : x ∈ (qChamber O 0).upper ↔ y ∈ (qSpec O 0).upperFace :=
          ⟨fun ⟨z,hz,he⟩ => (rawMotionAt O 0).injective 1 he ▸ hz,mem_image_of_mem _⟩
        rw [h1]
        have hyC : y ∈ M.mark.carrier := M.side_eq ▸ hyM
        have hcut : y ∉ rawCut O 0 .finish :=
          otherCut_off_germ O 0 (show CutRole.finish ≠ .middle by decide) (M.carrier_zone hyC)
        have hcap : y ∈ capAt O 0 (!(qSpec O 0).lowerEnd) (qSpec O 0).carrier := hbe.symm ▸ M.carrier_in hyC
        have h2 : y ∈ (qSpec O 0).upperFace ↔ y ∉ M.crop := by
          change y ∈ rawCut O 0 .finish ∪ (capAt O 0 (!(qSpec O 0).lowerEnd) _ \ (qSpec O 0).highBand.crop) ↔ _
          rw [hM_crop]; simp [hcut,hcap]
        rw [h2,M.cap_end y hyC]
        change y ∈ M.mark.upper ↔ t = 1
        rw [M.mark.side_upper ⟨y,hyM⟩]
        constructor
        · intro ht; exact Subtype.ext (by rw [← hsc,ht])
        · intro ht; exact Subtype.ext (by rw [hsc,ht])
      exact ⟨hxSide,hread.1,hread.2.1,hread.2.2.trans hsc,hLow,hHigh⟩
    refine ⟨?_,?_,?_⟩
    · obtain ⟨hS0,hR0,hSum,hH0,hL0,_⟩ := hpt 0
      refine ⟨_,⟨hS0,hL0.2 rfl⟩,hR0,?_⟩
      change J.depths.cut _ / bevelHeightSum false (J.depths.cut _,ridgeDepth O 0 j.1 _) = (0 : ℝ) at hH0
      rw [hSum,div_eq_zero_iff] at hH0
      have hf0 : J.depths.cut _ = 0 := hH0.resolve_right J.radius_pos.ne'
      change ridgeDepth O 0 j.1 _ + J.depths.cut _ = J.radius at hSum
      exact Prod.ext hf0 (by linarith)
    · obtain ⟨hS1,hR1,hSum,hH1,_,hU1⟩ := hpt 1
      refine ⟨_,⟨hS1,hU1.2 rfl⟩,hR1,?_⟩
      change J.depths.cut _ / bevelHeightSum false (J.depths.cut _,ridgeDepth O 0 j.1 _) = (1 : ℝ) at hH1
      rw [hSum,div_eq_one_iff_eq J.radius_pos.ne'] at hH1
      change ridgeDepth O 0 j.1 _ + J.depths.cut _ = J.radius at hSum
      exact Prod.ext hH1 (by linarith)
    · obtain ⟨hSm,hRm,hSum,hHm,hLm,hUm⟩ := hpt ⟨1/2,by norm_num⟩
      refine ⟨_,⟨hSm,?_⟩,hRm,hSum,hHm⟩
      rintro (hL | hU)
      · have := congrArg Subtype.val (hLm.1 hL); norm_num at this
      · have := congrArg Subtype.val (hUm.1 hU); norm_num at this
  exact hM_core false rfl hle

end Poincare4D.H2N
