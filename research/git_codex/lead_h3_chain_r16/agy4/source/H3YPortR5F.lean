import H3YLeavesR5F
import H3XFinalR5Port

/-! # H3YPortR5F — T3 Reduction on R5F to the frozen Master R4 H3 target
Re-proves the full reduction (`h3Target_of_named_leaves_R5F`) on the final R5F contract
to the exact frozen `PackageAtR5 I T`, `PackageR3 I.read.blueprint I.draft.flow`
(preserving `p.T = T` definitionally), and `H345.R2.CassonExtensionLeaf`, while also
exposing Point 1 `H2CharacteristicHeightNorm`, Point 2 vanishing Whitney framing defects
(`RelativeGaugeExtension`), and Row 10 `TowerCollarInvariants` (`frame_in_tower`). -/
noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H3Y

open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5Port H2R5PortBridge H3 H3X H345
open FiniteBranchingPlumbingTower Consumers ThreadingContract

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core)

/-! ## 1. Exact port from R5F to the frozen Master R4 H3 target -/

def canonicalTowerReadR5F (M : CanonicalMiddleR5F I T)
    (Ps : CanonicalPassR5F I T M) (D : CanonicalTowersR5F I T M Ps) :
    TowersAtR5 I T M.toMiddleAtR5 Ps.toPassAtR5 :=
  canonicalTowerRead I T M.toR5 Ps.toR5 D.toR5

def CanonicalPackageR5F.toAccepted (p : CanonicalPackageR5F I T) : PackageAtR5 I T :=
  (p.toR5).toAccepted I T

def CanonicalPackageR5F.toR3 (p : CanonicalPackageR5F I T) :
    PackageR3 I.read.blueprint I.draft.flow :=
  (p.toAccepted I T).toR3 I T

theorem CanonicalPackageR5F.selected_middle (p : CanonicalPackageR5F I T) :
    (p.toR3 I T).T = T := rfl

theorem CanonicalPackageR5F.casson (p : CanonicalPackageR5F I T) :
    CassonExtensionAtR5 I T (p.toAccepted I T) :=
  (p.toR5).casson I T

theorem CanonicalPackageR5F.casson_leaf (p : CanonicalPackageR5F I T) :
    H345.R2.CassonExtensionLeaf (p.toR3 I T) :=
  p.casson I T

/-! ## 2. Phase assemblies from the 12 named open R5F groups -/

def canonicalMiddleR5F_of_h3a_leaves (H : H3aLeavesOnR5F I T) : CanonicalMiddleR5F I T where
  a := ⟨H.levels.slabs, H.bSystem.bsys, H.kSystem.ksrc, H.kSystem.minus,
        H.xSystem.xsys, H.kSystem.xdisj⟩
  provenance := ⟨H.kSystem.surgery, H.kSystem.kflow, H.kSystem.xflow,
    fun i => ⟨⟨H.kSystem.plusDirect i, H.kSystem.minusDirect i⟩⟩, H.xSystem.agrees⟩
  lower_connected := H.levels.lower_connected
  middle_connected := H.levels.middle_connected
  bare_ascending_closed := H.initGeom.bare_ascending_closed
  bare_ascending_complement_connected := H.initGeom.bare_ascending_complement_connected
  initial_charts := H.initGeom.initial_charts
  initial_negligible := H.initGeom.initial_negligible
  N7_height := H.levels.N7_height
  M_height := H.levels.M_height
  N7_level := H.levels.N7_level
  M2_level := H.levels.M2_level
  N7_height_eq := H.levels.N7_height_eq
  M_height_eq := H.levels.M_height_eq
  BsourceFrame := H.bSeam.BsourceFrame
  BtargetFrame := H.bSeam.BtargetFrame
  Bsource := H.bSeam.Bsource
  Btarget := H.bSeam.Btarget
  Bsource_collar := H.bSeam.Bsource_collar
  Btarget_collar := H.bSeam.Btarget_collar
  Bprotected := H.bSeam.Bprotected
  Bradius := H.bSeam.Bradius
  Bradius_ok := H.bSeam.Bradius_ok
  Battachment := H.bSeam.Battachment
  Bshadows_disjoint := H.bSeam.Bshadows_disjoint
  plus_pushed := H.bSeam.plus_pushed
  minusRequest := H.bSeam.minusRequest
  minus_source := H.bSeam.minus_source
  minus_target := H.bSeam.minus_target
  minusSource_collar := H.bSeam.minusSource_collar
  minusTarget_collar := H.bSeam.minusTarget_collar
  minus_attachment := H.bSeam.minus_attachment
  minus_pushed := H.bSeam.minus_pushed
  minus_shadows_disjoint := H.bSeam.minus_shadows_disjoint
  minus_flow := H.bSeam.minus_flow
  origD_off_plus_collar := H.bSeam.origD_off_plus_collar
  origD_off_minus_collar := H.bSeam.origD_off_minus_collar
  casson_N7_shell := H.bSystem.casson_N7_shell
  casson_N7_boundary := H.bSystem.casson_N7_boundary

def canonicalPassR5_toR5F {I : AnchoredH3Input seed labels}
    {T : RawMiddle I.read.blueprint.core} {M : CanonicalMiddleR5F I T}
    (Ps : CanonicalPassR5 I T M.toR5) : CanonicalPassR5F I T M where
  toPassAtR5 := Ps.toPassAtR5
  pass_off_plus_collar := Ps.pass_off_plus_collar
  pass_off_minus_collar := Ps.pass_off_minus_collar
  pass_negligible := Ps.pass_negligible

theorem canonicalPassR5F_of_c3_leaves {I : AnchoredH3Input seed labels}
    {T : RawMiddle I.read.blueprint.core} (M : CanonicalMiddleR5F I T)
    (ident : IdentOnR5 I T M.toMiddleAtR5) (hC : H3cLeavesOnR5F I T M ident) :
    H3cFinalR5F I T M ident := by
  let f := passBasis_of_nonsingular (nonsingular_of_ident_on I T M.toMiddleAtR5 ident)
  obtain ⟨S, hoff⟩ := final_signed_family_of_native_steps (M := M.toR5) f hC.steps
  exact ⟨canonicalPassR5_toR5F (canonicalPass_of_checked S hoff (hC.finalCharts S hoff) (hC.finalNegligible S hoff))⟩

def canonicalTowersR5F_of_h3d_leaves (M : CanonicalMiddleR5F I T) (Ps : CanonicalPassR5F I T M)
    (Xt : H3dXTowerLeafR5F I T M Ps) (hCol : H3dCollarCleanLeafR5F I T M Ps Xt)
    (hFr : H3dWhitneyFramingLeafR5F I T M Ps Xt) : CanonicalTowersR5F I T M Ps where
  X := ⟨Xt.XT, Xt.pair, Xt.coverage, Xt.coverage_eq, Xt.frame, Xt.frame,
        Xt.frame_tower, Xt.frame_tower, Xt.attachment⟩
  Xsource_collar := Xt.Xsource_collar
  Xprotected := Xt.Xprotected
  Xradius := Xt.Xradius
  Xradius_ok := Xt.Xradius_ok
  not_moved := fun _ _ => rfl
  negligible := Xt.negligible
  X_off_D := Xt.X_off_D
  X_off_A := Xt.X_off_A
  X_off_plus := Xt.X_off_plus
  X_off_minus := Xt.X_off_minus
  Xshadow_injective := Xt.Xshadow_injective
  Xshadow_off_sheets := Xt.Xshadow_off_sheets
  Xshadow_off_towers := Xt.Xshadow_off_towers
  Xshadows_disjoint := Xt.Xshadows_disjoint
  Xshadow_off_copies := Xt.Xshadow_off_copies
  X_off_plus_collar := hCol.X_off_plus_collar
  X_off_minus_collar := hCol.X_off_minus_collar
  Xshadow_off_plus_collar := hCol.Xshadow_off_plus_collar
  Xshadow_off_minus_collar := hCol.Xshadow_off_minus_collar
  minusSourceFraming := hFr.minusSourceFraming
  minusTargetFraming := hFr.minusTargetFraming
  Xframing := hFr.Xframing

/-! ## 3. T3 MAIN THEOREM: reduction on R5F to the frozen Master R4 H3 target -/

/-- T3 MAIN THEOREM (`h3Target_of_named_leaves_R5F`): on ONE anchored `(I, T)` and ONE
selected `IdentOnR5`, the 12 named R5F open groups produce `p : CanonicalPackageR5F I T`
whose frozen target `p.toR3 I T : PackageR3 I.read.blueprint I.draft.flow` has
`(p.toR3 I T).T = T` and `H345.R2.CassonExtensionLeaf (p.toR3 I T)`, while also supplying
Point 1 `H2CharacteristicHeightNorm`, Point 2 `RelativeGaugeExtension` on all B-minus/X
towers, and Row 10 `frame_in_tower` on all source frames. -/
theorem h3Target_of_named_leaves_R5F (hA : H3aLeavesOnR5F I T)
    (ident : IdentOnR5 I T (canonicalMiddleR5F_of_h3a_leaves I T hA).toMiddleAtR5)
    (hC : H3cLeavesOnR5F I T (canonicalMiddleR5F_of_h3a_leaves I T hA) ident)
    (hD : ∀ Ps : CanonicalPassR5F I T (canonicalMiddleR5F_of_h3a_leaves I T hA),
      ∃ (Xt : H3dXTowerLeafR5F I T (canonicalMiddleR5F_of_h3a_leaves I T hA) Ps)
        (_ : H3dCollarCleanLeafR5F I T (canonicalMiddleR5F_of_h3a_leaves I T hA) Ps Xt),
        Nonempty (H3dWhitneyFramingLeafR5F I T (canonicalMiddleR5F_of_h3a_leaves I T hA) Ps Xt)) :
    ∃ p : CanonicalPackageR5F I T,
      (p.toR3 I T).T = T ∧
      H345.R2.CassonExtensionLeaf (p.toR3 I T) ∧
      H2CharacteristicHeightNorm I.read.blueprint ∧
      (∀ i j, RelativeGaugeExtension (rootR_pos _)
        (p.towers.minusSourceFraming i j).read.seamGauge
        (p.towers.minusSourceFraming i j).read.outerGauge) ∧
      (∀ i j, RelativeGaugeExtension (rootR_pos _)
        (p.towers.Xframing i j).read.seamGauge
        (p.towers.Xframing i j).read.outerGauge) ∧
      (∀ i j, range (p.middle.BsourceFrame i j).framed.frame ⊆
        range (p.middle.BsourceFrame i j).framed.tower.e) ∧
      (∀ i j, range (p.middle.minusRequest i j).sourceFrame.framed.frame ⊆
        range (p.middle.minusRequest i j).sourceFrame.framed.tower.e) ∧
      (∀ i j, range (p.towers.X.sourceFrame i j).framed.frame ⊆
        range (p.towers.X.sourceFrame i j).framed.tower.e) := by
  let M := canonicalMiddleR5F_of_h3a_leaves I T hA
  obtain ⟨Ps⟩ := canonicalPassR5F_of_c3_leaves M ident hC
  obtain ⟨Xt, hCol, ⟨hFr⟩⟩ := hD Ps
  let p : CanonicalPackageR5F I T :=
    ⟨M, ident, Ps, canonicalTowersR5F_of_h3d_leaves I T M Ps Xt hCol hFr⟩
  have hExt := r5f_framing_gauge_extension p
  have hFrIn := r5f_source_frames_in_tower p
  exact ⟨p, rfl, p.casson_leaf I T, r5f_implies_h2CharacteristicHeightNorm M,
    hExt.1, hExt.2.2, hFrIn.1, hFrIn.2.1, hFrIn.2.2⟩

#print axioms CanonicalPackageR5F.toR3
#print axioms CanonicalPackageR5F.casson_leaf
#print axioms canonicalPassR5F_of_c3_leaves
#print axioms h3Target_of_named_leaves_R5F
end Poincare4D.H3Y
