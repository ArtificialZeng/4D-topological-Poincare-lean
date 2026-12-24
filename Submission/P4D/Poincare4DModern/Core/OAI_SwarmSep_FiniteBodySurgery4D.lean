import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ProperAssembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FinitePush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CapExitParent4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Body-relative surgery interface audit.

The native radial exit and the meridional guides of the existing
transverse-copy construction are in the *old thickened body*. These
lemmas locate those sets even for a new cap with the same attaching
map. They do not assert that arbitrary body-relative surgery is
impossible: a different construction would have to avoid these seams. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

section Geometry

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- The actual upper-stage thickening, not just its 2-dimensional
core, is a subset of the old body excluded by v2. -/
theorem sepHeight2_branch_subset_body (G : SmoothModelHeight2Grope4D b)
    (i : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus) :
    (height2BranchStage G i).toThickened.thickening ⊆
      G.toEmbeddedCappedGrope4D.bodyCarrier := by
  cases i with
  | inl l =>
    exact (subset_iUnion (fun q => (G.stage2A q).toThickened.thickening) l).trans
      (subset_union_right.trans subset_union_left)
  | inr l =>
    exact (subset_iUnion (fun q => (G.stage2B q).toThickened.thickening) l).trans
      subset_union_right

/-- All boundary zero-sheet parameters of a replacement cap are
in the protected body, independent of its interior geometry. -/
theorem sepHeight2_boundary_zeroSheet_mem_body (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) (C : SmoothCap4D (height2CapBoundary G i))
    (u : Euc2) (hu : ‖u‖ = 1) :
    C.zeroSheetPush u ∈ G.toEmbeddedCappedGrope4D.bodyCarrier := by
  let v : ClosedD2 := ⟨u,mem_closedBall_zero_iff.mpr hu.le⟩
  let w : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let p : attachingRegion := ⟨(v,w),mem_sphere_zero_iff_norm.mpr hu⟩
  apply height2CapBoundary_subset_body G i
  refine ⟨p,?_⟩
  rw [← C.disc.agrees_boundary p]
  exact (C.zeroSheetPush_eq_core v).symm

/-- No endpoint on the actual top-cap boundary can meet the open-room
endpoint premise of the relative arc push-down engine if its support
must avoid the old body. -/
theorem sepHeight2_no_protected_arc_endpoint (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) (C : SmoothCap4D (height2CapBoundary G i))
    (V : Set M) (hV : Disjoint V G.toEmbeddedCappedGrope4D.bodyCarrier) :
    ¬ ∃ u : Euc2, ‖u‖ = 1 ∧ C.zeroSheetPush u ∈ V := by
  rintro ⟨u,hu,hmem⟩
  exact Set.disjoint_left.mp hV hmem (sepHeight2_boundary_zeroSheet_mem_body G i C u hu)

/-- The precise endpoint and relative-target premises of
`exists_pushDown_coreCrossing_avoiding_finite` cannot be met with
a support disjoint from the original body. Allowing a finite set
of forbidden target parameters B does not solve the problem. -/
theorem sepHeight2_no_relativePushPremises
    (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G)
    (C : SmoothCap4D (height2CapBoundary G i))
    (V : Set M) (hV : Disjoint V G.toEmbeddedCappedGrope4D.bodyCarrier)
    (B : Set Euc2) :
    ¬ ((∀ u ∈ ClosedD2, u ∉ B → C.zeroSheetPush u ∈ V) ∧
      ∃ u_end : Euc2, ‖u_end‖ = 1 ∧ u_end ∉ B) := by
  rintro ⟨hDV,u,hu,huB⟩
  exact sepHeight2_no_protected_arc_endpoint G i C V hV
    ⟨u,hu,hDV u (mem_closedBall_zero_iff.mpr hu.le) huB⟩

/-- The full cap frame is not a compact subset of a body-free open
set, even when all its open-base fibers are in that open set. -/
theorem sepHeight2_no_fullFrame_in_bodyFreeOpen
    (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G)
    (C : SmoothCap4D (height2CapBoundary G i))
    (V : Set M) (hV : Disjoint V G.toEmbeddedCappedGrope4D.bodyCarrier) :
    ¬ range C.disc.framing ⊆ V := by
  intro hCV
  exact sepHeight2_no_protected_arc_endpoint G i C V hV
    ⟨basePointS1.1,mem_sphere_zero_iff_norm.mp basePointS1.2,by
      change C.zeroSheetPush (boundaryS1ToD2 basePointS1).1 ∈ V
      rw [C.zeroSheetPush_eq_core (boundaryS1ToD2 basePointS1)]
      exact hCV (C.disc.range_core_subset ⟨boundaryS1ToD2 basePointS1,rfl⟩)⟩

/-- At any actual upper attaching circle, the radial extension for
sufficiently small positive parameters maps into the original thickened
body. This uses the smooth exit theorem, not merely boundary inclusion. -/
theorem sepHeight2_native_radialExit_in_body
    (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G)
    (C : SmoothCap4D (height2CapBoundary G i))
    (hClear : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier) (θ : BoundaryS1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), C.zeroSheetPush ((1+t) • θ.1) ∈
      G.toEmbeddedCappedGrope4D.bodyCarrier := by
  rcases i with ⟨i,j⟩
  let S := height2BranchStage G i
  have hS := sepHeight2_branch_subset_body G i
  have hDisj := hClear.mono_right hS
  cases j with
  | inl l =>
    exact (C.eventually_exit_into_parentA S l hDisj θ).mono
      (fun _ ht => hS (S.toThickened.intSet_subset ht))
  | inr l =>
    exact (C.eventually_exit_into_parentB S l hDisj θ).mono
      (fun _ ht => hS (S.toThickened.intSet_subset ht))

/-- A guide lying in an original root torus lies in the protected body. -/
theorem sepHeight2_rootTorus_subset_body (G : SmoothModelHeight2Grope4D b)
    (j : Fin G.stage1.toThickened.genus) :
    G.stage1.torusMap j '' modelPuncturedTorus4D ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier := by
  have hT : G.stage1.torusMap j '' modelPuncturedTorus4D ⊆ G.stage1.toThickened.thickening := by
    rw [G.stage1.thickening_eq]
    exact (subset_iUnion (fun l => G.stage1.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right
  exact hT.trans (subset_union_left.trans subset_union_left)

/-- The subset chain supplied by the factory places the *entire
parallel meridional guide* and its attaching range inside the old
root body. Every cap contracted with that same guide boundary retains
the attaching range in the old body. -/
theorem sepHeight2_factoryGuide_boundary_in_body
    (G : SmoothModelHeight2Grope4D b) (j : Fin G.stage1.toThickened.genus)
    {b₀ b' : FramedDiskBoundary M K} (D₀ : SmoothCap4D b₀) (D : SmoothCap4D b')
    (hD₀ : range D₀.disc.framing ⊆ G.stage1.torusMap j '' modelPuncturedTorus4D)
    (hD : range D.disc.framing ⊆ range D₀.disc.framing) :
    range D.disc.framing ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier ∧
      range b'.map ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier := by
  have hBody := hD.trans (hD₀.trans (sepHeight2_rootTorus_subset_body G j))
  refine ⟨hBody,?_⟩
  rintro _ ⟨p,rfl⟩
  exact hBody ⟨p.1,D.disc.agrees_boundary p⟩

/-- Direct tubing into a guide-bound contracted cap cannot keep the
tubing seam in a body-free region. In particular, doing the contractions
in pairwise disjoint supports does not repair the seam obstruction. -/
theorem sepHeight2_no_bodyFree_factoryTube
    (G : SmoothModelHeight2Grope4D b) (j : Fin G.stage1.toThickened.genus)
    {b₀ b' : FramedDiskBoundary M K} (D₀ : SmoothCap4D b₀) (D E : SmoothCap4D b')
    (hD₀ : range D₀.disc.framing ⊆ G.stage1.torusMap j '' modelPuncturedTorus4D)
    (hD : range D.disc.framing ⊆ range D₀.disc.framing)
    (V : Set M) (hV : Disjoint V G.toEmbeddedCappedGrope4D.bodyCarrier) :
    ¬ range E.disc.core ⊆ V := by
  have hB := (sepHeight2_factoryGuide_boundary_in_body G j D₀ D hD₀ hD).2
  let v := boundaryS1ToD2 basePointS1
  let p : attachingRegion := ⟨(v,⟨0,mem_closedBall_self zero_le_one⟩),basePointS1.2⟩
  have he : E.disc.core v = b'.map p := E.disc.agrees_boundary p
  intro hE
  exact Set.disjoint_left.mp hV (hE ⟨v,rfl⟩) (hB ⟨p,he.symm⟩)


/-- Height-one mother open caps avoid its entire body. The factory's
two subset relations through this common mother therefore give
cross-copy open-cap/body clearance, which is stronger than body
pairwise disjointness alone. -/
theorem sepHeightOne_openCaps_disjoint_body
    (T : SmoothModelGrope4D b 1) :
    Disjoint (SmoothModelGrope4D.openCapsCarrier (h := 1) T)
      (SmoothModelGrope4D.bodyCarrier (h := 1) T) := by
  change Disjoint
    ((⋃ j, (T.childA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
      (⋃ j, (T.childB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (SmoothModelGrope4D.bodyCarrier (h := 1) T)
  apply Disjoint.union_left
  · exact disjoint_iUnion_left.mpr fun j => T.child_openCaps_disj_body (.inl j)
  · exact disjoint_iUnion_left.mpr fun j => T.child_openCaps_disj_body (.inr j)

/-- Any cap's full frame lies in its open-base frame or attaching
range, including the boundary of every normal fiber. -/
theorem sepCap_range_subset_open_union_boundary
    (C : SmoothCap4D b) :
    range C.disc.framing ⊆
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ range b.map := by
  rintro _ ⟨p,rfl⟩
  by_cases h : (p.1 : Euc2) ∈ OpenD2
  · exact Or.inl ⟨p,h,rfl⟩
  · have he : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
        (le_of_not_gt fun hh => h (mem_ball_zero_iff.mpr hh))
    let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr he⟩
    exact Or.inr ⟨q,(C.disc.agrees_boundary q).symm⟩

theorem sepHeightOne_caps_subset_open_union_body
    (T : SmoothModelGrope4D b 1) :
    SmoothModelGrope4D.capsCarrier (h := 1) T ⊆
      SmoothModelGrope4D.openCapsCarrier (h := 1) T ∪ SmoothModelGrope4D.bodyCarrier (h := 1) T := by
  rintro x (hx|hx)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rcases sepCap_range_subset_open_union_boundary (T.childA j) hj with h|h
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j,h⟩))
    · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,h⟩)))
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rcases sepCap_range_subset_open_union_boundary (T.childB j) hj with h|h
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,h⟩))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j,h⟩))

/-- The actual factory, on the actual converted height-two grope,
produces parallel guides with their entire framing in the old body.
This theorem extracts the original witness data; it does not assume
that the parallel caps are disjoint or can be contracted in the
exterior of the old body. -/
theorem sepHeight2_factory_actualGuides
    (G : SmoothModelHeight2Grope4D b) (N : Set M)
    (hFactory : HeightTwoTransverseCopyProperty G.toSmoothModelGrope2 N)
    (j : Fin G.stage1.toThickened.genus) (m : ℕ) :
    ∃ (b_par : Fin m → FramedDiskBoundary M K)
      (T : ∀ i, SmoothModelGrope4D (b_par i) 1)
      (D : ∀ i, SmoothCap4D (b_par i)),
      Pairwise (fun i l => Disjoint
        (SmoothModelGrope4D.bodyCarrier (h := 1) (T i))
        (SmoothModelGrope4D.bodyCarrier (h := 1) (T l))) ∧
      Pairwise (fun i l => Disjoint (range (D i).disc.framing)
        (range (D l).disc.framing)) ∧
      (∀ i, (SmoothModelGrope4D.carrier (h := 1) (T i)) ⊆ N) ∧
      (∀ i, range (D i).disc.framing ⊆ N) ∧
      (∀ i, range (D i).disc.framing ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ i, range (b_par i).map ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ i l, Disjoint (SmoothModelGrope4D.openCapsCarrier (h := 1) (T i))
        (SmoothModelGrope4D.bodyCarrier (h := 1) (T l))) ∧
      (∀ i l, i ≠ l → Disjoint (SmoothModelGrope4D.capsCarrier (h := 1) (T i))
        (SmoothModelGrope4D.bodyCarrier (h := 1) (T l))) := by
  obtain ⟨α,ρ,hα0,hα,hρ0,hρ,T₀,_hTB,_hTC,_hTO,hD₀,
    β,s,hβ,hs0,hs32,T,D,hBody,_hCaps,hOpen,hD,hTpw,hDpw,hTN,hDN⟩ :=
    hFactory j m
  let hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 1)).trans (by norm_num)
  let b_link := linkAnnMeridBdry G.stage1 j hα0 hα16 hρ0 hρ
  let D₀ := linkAnnMeridCap G.stage1 j hα0 hα16 hρ0 hρ
  let b_par (i : Fin m) := b_link.subDisc
    (((hβ i).trans (gropeShiftBound_le_200 1)).trans (by norm_num)) hs0 hs32
  have hh (i : Fin m) := sepHeight2_factoryGuide_boundary_in_body G j D₀.1 (D i) hD₀ (hD i)
  have hOB (i l : Fin m) : Disjoint (SmoothModelGrope4D.openCapsCarrier (h := 1) (T i))
      (SmoothModelGrope4D.bodyCarrier (h := 1) (T l)) :=
    (sepHeightOne_openCaps_disjoint_body T₀).mono (hOpen i) (hBody l)
  refine ⟨b_par,T,D,hTpw,hDpw,hTN,hDN,fun i => (hh i).1,fun i => (hh i).2,hOB,?_⟩
  intro i l hil
  exact ((hOB i l).union_left (hTpw hil)).mono_left
    (sepHeightOne_caps_subset_open_union_body (T i))

/-- The common seam of a contracted transverse copy cannot survive as
an interior seam of a cap that avoids the original body. This fact
applies regardless of how the cap is parametrized or contracted. -/
theorem sepHeight2_no_retained_factorySeam
    (G : SmoothModelHeight2Grope4D b) {b' b_rec : FramedDiskBoundary M K}
    (hSeam : range b'.map ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier)
    (E : SmoothCap4D b') (C : SmoothCap4D b_rec)
    (hClear : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier) :
    ¬ (∀ θ : BoundaryS1, ∃ u : ClosedD2, (u : Euc2) ∈ OpenD2 ∧
      C.disc.core u = E.disc.core (boundaryS1ToD2 θ)) := by
  intro hGlue
  obtain ⟨u,hu,he⟩ := hGlue basePointS1
  let w : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let p : attachingRegion := ⟨(boundaryS1ToD2 basePointS1,w),basePointS1.2⟩
  have hE : E.disc.core (boundaryS1ToD2 basePointS1) = b'.map p :=
    E.disc.agrees_boundary p
  exact Set.disjoint_left.mp hClear ⟨(u,w),hu,rfl⟩
    (hSeam ⟨p,(he.trans hE).symm⟩)


/-- The contraction-room premise of the existing balanced contraction
cannot hold in the old-body complement for a factory-boundary stage.
This holds before imposing any disjointness among the top caps. -/
theorem sepHeight2_no_exterior_contraction_room
    (G : SmoothModelHeight2Grope4D b) {b' : FramedDiskBoundary M K}
    (hSeam : range b'.map ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier)
    (S : SmoothModelSurfaceStage4D b') (U : Set M)
    (hU : Disjoint U G.toEmbeddedCappedGrope4D.bodyCarrier) :
    ¬ S.toThickened.thickening ⊆ U := by
  intro hS
  let p : attachingRegion := ⟨(boundaryS1ToD2 basePointS1,
    ⟨0,mem_closedBall_self zero_le_one⟩),basePointS1.2⟩
  have hp : b'.map p ∈ range b'.map := ⟨p,rfl⟩
  exact Set.disjoint_left.mp hU (hS (S.toThickened.bdry_subset hp)) (hSeam hp)

end Geometry


section V3
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- At the actual V3 handoff, the intended protected support cannot
contain even one of the target cap's boundary zero-sheet points.
Using the full handoff Q rather than a copy abstraction does not
remove this incompatibility of the native push-down hypothesis. -/
theorem sepV3_no_protected_arc_endpoint
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (Cgen : ∀ k, V3PreparedTransverseCaps Q k) (k l : OG.κ)
    (i : Height2CapIndex (G_W l)) :
    ¬ ∃ u : Euc2, ‖u‖ = 1 ∧ ((Cgen l).cap i).zeroSheetPush u ∈ sepSurgeryOpen Q k := by
  apply sepHeight2_no_protected_arc_endpoint (G_W l) i ((Cgen l).cap i)
  exact Set.disjoint_left.mpr fun x hx hb =>
    hx.2 (Or.inl (mem_iUnion.mpr ⟨l,hb⟩))

/-- The original V3 prepared caps already have all body, dual, obstacle
and shell clearances required for the *open-base* surgery region.
This is genuine positive input for a different exterior-only move. -/
theorem sepV3_prepared_openBase_in_surgeryOpen
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
    (hNsmall : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (k : OG.κ) (i : Height2CapIndex (G_W k)) :
    ((Cgen k).cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      sepSurgeryOpen Q k := by
  intro x hx
  have hBand : N₀ k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) :=
    small_set_subset_sepShellBand (hNsmall k) (hGW k (sepGropeAnchor_mem_carrier G_W k))
  have hFr : x ∈ range ((Cgen k).cap i).disc.framing := image_subset_range _ _ hx
  refine ⟨⟨hBand ((Cgen k).cap_sub i hFr),(Cgen k).cap_open_ext i hx⟩,?_⟩
  rintro (hb|hd)
  · obtain ⟨l,hl⟩ := mem_iUnion.mp hb
    exact Set.disjoint_left.mp ((Cgen k).cap_open_body i l) hx hl
  · obtain ⟨l,hl⟩ := mem_iUnion.mp hd
    exact Set.disjoint_left.mp ((Cgen k).cap_dual i l) hFr hl

end V3

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepHeight2_branch_subset_body
#print axioms Poincare4DModern.Core.sepHeight2_boundary_zeroSheet_mem_body
#print axioms Poincare4DModern.Core.sepHeight2_no_protected_arc_endpoint
#print axioms Poincare4DModern.Core.sepHeight2_native_radialExit_in_body
#print axioms Poincare4DModern.Core.sepHeight2_rootTorus_subset_body
#print axioms Poincare4DModern.Core.sepHeight2_factoryGuide_boundary_in_body
#print axioms Poincare4DModern.Core.sepHeight2_no_bodyFree_factoryTube

#print axioms Poincare4DModern.Core.sepHeight2_factory_actualGuides
#print axioms Poincare4DModern.Core.sepHeight2_no_retained_factorySeam
#print axioms Poincare4DModern.Core.sepV3_no_protected_arc_endpoint
#print axioms Poincare4DModern.Core.sepV3_prepared_openBase_in_surgeryOpen

#print axioms Poincare4DModern.Core.sepHeightOne_openCaps_disjoint_body
#print axioms Poincare4DModern.Core.sepCap_range_subset_open_union_boundary
#print axioms Poincare4DModern.Core.sepHeightOne_caps_subset_open_union_body
#print axioms Poincare4DModern.Core.sepHeight2_no_exterior_contraction_room

#print axioms Poincare4DModern.Core.sepHeight2_no_relativePushPremises
#print axioms Poincare4DModern.Core.sepHeight2_no_fullFrame_in_bodyFreeOpen
