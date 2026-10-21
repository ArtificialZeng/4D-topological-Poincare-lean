import QuotientComparison

/-!
# CL-ACTUAL-RESIDUAL-QUOTIENT, CP1 + CP2: the actual decomposition quotients of the original design are homeomorphic

Root dispatch `8b41c350a`. The generic `Comparison` is applied twice. In both, the quotient maps and the relation are
the PRE-EXISTING `CassonDecompositionEnds.Regions` ones. There is no residual shrinking, nullity, or desired-map
hypothesis.

* **CP1, parameters.** `designQuotientHomeomorph T : (actualRegions T).Space ≃ₜ (standardRegions T).Space`, for every
  original `LevelTree T`:
  - `designQuotient_exterior`: an actual exterior class goes to the class of `designExteriorHomeomorph T x`;
  - `designQuotient_endPoint`: `endPoint b ↦ endPoint b` for EVERY original branch;
  - `designQuotient_branchFiber`: the WHOLE branch fiber goes to that single class;
  - `designQuotient_outer`: the complete original outer torus keeps its exact quotient class.
* **CP2, the root boundary sphere.** The regions are the ORIGINAL coface regions `range (actualPoint T D w)`
  (`actualPoint` is literally `nodeEmbedding T D w (cofaceParam _ a)`) and `range (standardPoint T D w)`.
  - Strict nesting comes from the 3D open-image lemma `isOpen_rootCoface_image` (the root coface parametrization is
    open on the open solid torus), transported by `rootMap`.
  - `rootQuotientHomeomorph T` has the same laws.
  - `rootQuotient_attach` and `rootQuotient_parentOuter`: the WHOLE root attaching solid torus keeps its quotient
    formula.
  - `rootQuotient_coface`: on coface classes the map is the parameter one, transported.

Not claimed:
- an ambient extension across the residual sets, a null decomposition, cellularity, or Edwards/Bing shrinkability;
- a completed design, six-stage mitosis, Casson standardness, Whitney/DET, a proper product, or Poincaré;
- any identification with the completed Freedman 4D Casson quotient.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualResidualQuotient

open Set Metric Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualDesignComplement
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)

/-! ## CP1: the parameter quotient homeomorphism -/

/-- The comparison datum of the original design in coface parameters. -/
def designComparison (T : LevelTree) : Comparison (treeParent T) Parameters Parameters where
  SA := actualRegions T
  SS := standardRegions T
  F := designFamily T
  hA _ := rfl
  hS _ := rfl
  setwise D d hd w := (designMap_design T D).setwise d hd w
  strictA := actualRegions_strict T
  strictS := standardRegions_strict T

/-- **The homeomorphism of the two EXISTING decomposition quotients**, in coface parameters. -/
def designQuotientHomeomorph (T : LevelTree) : (actualRegions T).Space ≃ₜ (standardRegions T).Space :=
  (designComparison T).quotientHomeomorph

theorem designQuotient_exterior (T : LevelTree) (x : actualExterior T) :
    designQuotientHomeomorph T ((actualRegions T).quotientMap x.val) =
      (standardRegions T).quotientMap (designExteriorHomeomorph T x).val :=
  (designComparison T).quotientHomeomorph_exterior x.val x.2

theorem designQuotient_endPoint (T : LevelTree) (b : TreeBranch T) :
    designQuotientHomeomorph T ((actualRegions T).endPoint b) = (standardRegions T).endPoint b :=
  (designComparison T).quotientHomeomorph_endPoint b

theorem designQuotient_branchFiber (T : LevelTree) (b : TreeBranch T) {x : Parameters}
    (hx : x ∈ (actualRegions T).branchFiber b) :
    designQuotientHomeomorph T ((actualRegions T).quotientMap x) = (standardRegions T).endPoint b :=
  (designComparison T).quotientHomeomorph_branchFiber b hx

theorem designQuotient_symm_exterior (T : LevelTree) (y : standardExterior T) :
    (designQuotientHomeomorph T).symm ((standardRegions T).quotientMap y.val) =
      (actualRegions T).quotientMap ((designExteriorHomeomorph T).symm y).val :=
  (designComparison T).quotientHomeomorph_symm_exterior y.val y.2

theorem designQuotient_symm_endPoint (T : LevelTree) (b : TreeBranch T) :
    (designQuotientHomeomorph T).symm ((standardRegions T).endPoint b) = (actualRegions T).endPoint b :=
  (designComparison T).quotientHomeomorph_symm_endPoint b

/-- **The complete original outer torus keeps its exact quotient class.** -/
theorem designQuotient_outer (T : LevelTree) (a : Parameters) (ha : a ∈ boundaryP) :
    designQuotientHomeomorph T ((actualRegions T).quotientMap a) = (standardRegions T).quotientMap a := by
  have h := designQuotient_exterior T ⟨a, boundaryP_mem_actualExterior T a ha⟩
  rw [designExteriorHomeomorph_outer T a ha] at h
  exact h

/-! ## CP2: the root boundary sphere, on the original `nodeEmbedding` cofaces -/

section Root

variable (T : LevelTree)

theorem continuous_actualPoint (d : ℕ) (w : Vertex T d) : Continuous (actualPoint T d w) := by
  have h : actualPoint T d w = rootCoface T ∘ actPath T d w := funext (actualPoint_eq T d w)
  rw [h]
  exact (continuous_rootCoface T).comp (continuous_actPath T d w)

theorem continuous_standardPoint (d : ℕ) (w : Vertex T d) : Continuous (standardPoint T d w) :=
  (continuous_rootCoface T).comp (continuous_stdPath T d w)

theorem range_actualPoint (d : ℕ) (w : Vertex T d) :
    range (actualPoint T d w) = rootCoface T '' range (actPath T d w) := by
  rw [← range_comp]
  exact congrArg range (funext (actualPoint_eq T d w))

theorem range_standardPoint (d : ℕ) (w : Vertex T d) :
    range (standardPoint T d w) = rootCoface T '' range (stdPath T d w) := by
  rw [← range_comp]
  rfl

/-- **The actual regions in the root boundary sphere**: the ORIGINAL coface regions of `nodeEmbedding`. -/
def rootActualRegions : CassonDecompositionEnds.Regions (treeParent T) (BoundarySphere (rootN T)) where
  region D w := range (actualPoint T D w)
  compact D w := isCompact_range (continuous_actualPoint T D w)
  nonempty D w := ⟨_, basePoint, rfl⟩
  nested D w := by
    show range (actualPoint T (D + 1) w) ⊆ range (actualPoint T D (treeParent T D w))
    rw [range_actualPoint, range_actualPoint]
    exact image_mono ((actualRegions T).nested D w)
  disjoint D := fun v w h => by
    show Disjoint (range (actualPoint T D v)) (range (actualPoint T D w))
    rw [range_actualPoint, range_actualPoint]
    exact (disjoint_image_iff (injective_rootCoface T)).2 (disjoint_actPath T D h)

/-- The standard regions in the root boundary sphere. -/
def rootStdRegions : CassonDecompositionEnds.Regions (treeParent T) (BoundarySphere (rootN T)) where
  region D w := range (standardPoint T D w)
  compact D w := isCompact_range (continuous_standardPoint T D w)
  nonempty D w := ⟨_, basePoint, rfl⟩
  nested D w := by
    show range (standardPoint T (D + 1) w) ⊆ range (standardPoint T D (treeParent T D w))
    rw [range_standardPoint, range_standardPoint]
    exact image_mono ((standardRegions T).nested D w)
  disjoint D := fun v w h => by
    show Disjoint (range (standardPoint T D v)) (range (standardPoint T D w))
    rw [range_standardPoint, range_standardPoint]
    exact (disjoint_image_iff (injective_rootCoface T)).2 (disjoint_stdPath T D h)

theorem rootActualRegions_limitSet : (rootActualRegions T).limitSet = rootActualEnds T := rfl

theorem rootStdRegions_limitSet : (rootStdRegions T).limitSet = rootStdEnds T := rfl

/-- The root branch fibers are the intersections of the ORIGINAL nested coface regions along the branch. -/
theorem rootActualRegions_branchFiber (b : TreeBranch T) :
    (rootActualRegions T).branchFiber b = ⋂ n, range (actualPoint T n (b.val n)) := rfl

/-- The root setwise law: the lift of `designMap T D` carries each original coface region of depth `≤ D` onto its
standard tube. -/
theorem rootMap_setwise (D d : ℕ) (hd : d ≤ D) (w : Vertex T d) :
    rootMap T D '' range (actualPoint T d w) = range (standardPoint T d w) := by
  rw [range_actualPoint, range_standardPoint, ← image_comp, rootMap_comp, image_comp,
    (designMap_design T D).setwise d hd w]

/-! ### The root coface parametrization is open on the open solid torus -/

theorem rescale_mem (x : BoundarySphere (rootN T)) :
    (2 / FiniteKinkPorts.outerRadius (rootN T)) • ((x.1 : CompactHandle (rootN T)).1 : ℂ) ∈ closedBall (0 : ℂ) 2 := by
  have hR := FiniteKinkPorts.outerRadius_pos (rootN T)
  have hx := mem_closedBall_zero_iff.1 (x.1 : CompactHandle (rootN T)).1.2
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos two_pos hR).le]
  calc 2 / FiniteKinkPorts.outerRadius (rootN T) * ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖
      ≤ 2 / FiniteKinkPorts.outerRadius (rootN T) * FiniteKinkPorts.outerRadius (rootN T) :=
        mul_le_mul_of_nonneg_left hx (div_pos two_pos hR).le
    _ = 2 := div_mul_cancel₀ 2 hR.ne'

/-- The coface parameters of a boundary point (the explicit inverse formula, on the whole sphere). -/
def sphereParam (x : BoundarySphere (rootN T)) : Parameters :=
  (((((x.1 : CompactHandle (rootN T)).2 : ℂ)).arg : Real.Angle),
    ⟨(2 / FiniteKinkPorts.outerRadius (rootN T)) • ((x.1 : CompactHandle (rootN T)).1 : ℂ), rescale_mem T x⟩)

/-- The open part of the boundary sphere with the base strictly inside. -/
def innerSphere : Set (BoundarySphere (rootN T)) :=
  {x | ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖ < FiniteKinkPorts.outerRadius (rootN T)}

theorem isOpen_innerSphere : IsOpen (innerSphere T) :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
    continuous_const

theorem normal_of_inner (x : BoundarySphere (rootN T)) (hx : x ∈ innerSphere T) :
    ‖((x.1 : CompactHandle (rootN T)).2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius :=
  x.2.resolve_left (ne_of_lt hx)

theorem continuousOn_sphereParam : ContinuousOn (sphereParam T) (innerSphere T) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hne : ((x.1 : CompactHandle (rootN T)).2 : ℂ) ≠ 0 := by
    intro h0
    have hn := normal_of_inner T x hx
    rw [h0, norm_zero] at hn
    exact absurd hn.symm (by norm_num [GlobalSelfPlumbing.normalRadius])
  apply ContinuousAt.prodMk
  · have hf : Continuous (fun y : BoundarySphere (rootN T) => ((y.1 : CompactHandle (rootN T)).2 : ℂ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hg := ContinuousAt.comp (g := fun z : ℂ => (z.arg : Real.Angle))
      (f := fun y : BoundarySphere (rootN T) => ((y.1 : CompactHandle (rootN T)).2 : ℂ)) (x := x)
      (Complex.continuousAt_arg_coe_angle hne) hf.continuousAt
    exact hg
  · exact ((((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul
      (2 / FiniteKinkPorts.outerRadius (rootN T))).subtype_mk _)).continuousAt

theorem rootCoface_sphereParam (x : BoundarySphere (rootN T)) (hx : x ∈ innerSphere T) :
    rootCoface T (sphereParam T x) = x :=
  congrArg Subtype.val (cofaceMap_cofaceInv (rootN T) ⟨x, normal_of_inner T x hx⟩)

theorem sphereParam_rootCoface (a : Parameters) : sphereParam T (rootCoface T a) = a := by
  have h1 := (cofaceHomeomorph (rootN T)).symm_apply_apply a
  rw [cofaceHomeomorph_symm_apply] at h1
  exact h1

/-- **The root coface parametrization maps open subsets of the open solid torus to open subsets of the boundary
sphere.** -/
theorem isOpen_rootCoface_image (U : Set Parameters) (hU : IsOpen U) (hUi : U ⊆ interiorP) :
    IsOpen (rootCoface T '' U) := by
  have heq : rootCoface T '' U = innerSphere T ∩ sphereParam T ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, ?_⟩
      · have hR := FiniteKinkPorts.outerRadius_pos (rootN T)
        have hlt : ‖(a.2 : ℂ)‖ < 2 := hUi ha
        change ‖(FiniteKinkPorts.outerRadius (rootN T) / 2) • (a.2 : ℂ)‖ < _
        rw [norm_smul, Real.norm_of_nonneg (div_pos hR two_pos).le]
        nlinarith
      · show sphereParam T (rootCoface T a) ∈ U
        rw [sphereParam_rootCoface]
        exact ha
    · rintro ⟨hx, hxU⟩
      exact ⟨sphereParam T x, hxU, rootCoface_sphereParam T x hx⟩
  rw [heq]
  exact (continuousOn_sphereParam T).isOpen_inter_preimage (isOpen_innerSphere T) hU

/-! ### Strict nesting in the root boundary sphere -/

theorem rootStdRegions_strict (n : ℕ) (v : Fin (T.width (n + 1))) :
    (rootStdRegions T).region (n + 1) v ⊆ interior ((rootStdRegions T).region n (treeParent T n v)) := by
  show range (standardPoint T (n + 1) v) ⊆ interior (range (standardPoint T n (treeParent T n v)))
  rw [range_standardPoint, range_standardPoint]
  have hsub : stdPath T n (treeParent T n v) '' interiorP ⊆ interiorP := by
    rintro _ ⟨a, ha, rfl⟩
    exact stdPath_interior T n _ a ha
  have hopen := isOpen_rootCoface_image T _ (isOpen_stdPath_interiorP T n (treeParent T n v)) hsub
  exact (image_mono (stdTube_succ_subset_image T n v)).trans
    (interior_maximal (image_mono (image_subset_range _ _)) hopen)

theorem rootActualRegions_strict (n : ℕ) (v : Fin (T.width (n + 1))) :
    (rootActualRegions T).region (n + 1) v ⊆ interior ((rootActualRegions T).region n (treeParent T n v)) := by
  show range (actualPoint T (n + 1) v) ⊆ interior (range (actualPoint T n (treeParent T n v)))
  intro x hx
  have h1 := rootMap_setwise T (n + 1) (n + 1) le_rfl v
  have h2 := rootMap_setwise T (n + 1) n (Nat.le_succ n) (treeParent T n v)
  have hGx : rootMap T (n + 1) x ∈ interior (range (standardPoint T n (treeParent T n v))) := by
    apply rootStdRegions_strict T n v
    show rootMap T (n + 1) x ∈ range (standardPoint T (n + 1) v)
    rw [← h1]
    exact mem_image_of_mem _ hx
  rw [← h2, ← (rootMap T (n + 1)).image_interior] at hGx
  obtain ⟨y, hy, hyx⟩ := hGx
  rw [(rootMap T (n + 1)).injective hyx] at hy
  exact hy

/-! ### The root quotient homeomorphism -/

/-- The comparison datum of the original design in the root boundary sphere. -/
def rootComparison : Comparison (treeParent T) (BoundarySphere (rootN T)) (BoundarySphere (rootN T)) where
  SA := rootActualRegions T
  SS := rootStdRegions T
  F := rootFamily T
  hA _ := rfl
  hS _ := rfl
  setwise D d hd w := rootMap_setwise T D d hd w
  strictA := rootActualRegions_strict T
  strictS := rootStdRegions_strict T

/-- **The homeomorphism of the two EXISTING decomposition quotients of the root boundary sphere.** -/
def rootQuotientHomeomorph : (rootActualRegions T).Space ≃ₜ (rootStdRegions T).Space :=
  (rootComparison T).quotientHomeomorph

theorem rootQuotient_exterior (x : rootActualExterior T) :
    rootQuotientHomeomorph T ((rootActualRegions T).quotientMap x.val) =
      (rootStdRegions T).quotientMap (rootExteriorHomeomorph T x).val :=
  (rootComparison T).quotientHomeomorph_exterior x.val x.2

theorem rootQuotient_endPoint (b : TreeBranch T) :
    rootQuotientHomeomorph T ((rootActualRegions T).endPoint b) = (rootStdRegions T).endPoint b :=
  (rootComparison T).quotientHomeomorph_endPoint b

theorem rootQuotient_branchFiber (b : TreeBranch T) {x : BoundarySphere (rootN T)}
    (hx : x ∈ (rootActualRegions T).branchFiber b) :
    rootQuotientHomeomorph T ((rootActualRegions T).quotientMap x) = (rootStdRegions T).endPoint b :=
  (rootComparison T).quotientHomeomorph_branchFiber b hx

theorem rootQuotient_symm_endPoint (b : TreeBranch T) :
    (rootQuotientHomeomorph T).symm ((rootStdRegions T).endPoint b) = (rootActualRegions T).endPoint b :=
  (rootComparison T).quotientHomeomorph_symm_endPoint b

/-- **The WHOLE original root attaching solid torus keeps its exact quotient formula.** -/
theorem rootQuotient_attach (x : BoundarySphere (rootN T))
    (hx : ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootN T)) :
    rootQuotientHomeomorph T ((rootActualRegions T).quotientMap x) = (rootStdRegions T).quotientMap x := by
  have h := rootQuotient_exterior T ⟨x, attach_mem_rootActualExterior T x hx⟩
  rw [rootExteriorHomeomorph_attach T x hx] at h
  exact h

/-- In particular every point `parentOuterN p` of the original parent outer torus, normal rim included. -/
theorem rootQuotient_parentOuter (p : FiniteKinkPorts.OuterTorus (rootN T)) :
    rootQuotientHomeomorph T ((rootActualRegions T).quotientMap (parentOuterN p)) =
      (rootStdRegions T).quotientMap (parentOuterN p) :=
  rootQuotient_attach T _ (parentOuterN_base T p)

/-- On coface classes, the root quotient homeomorphism is the parameter exterior homeomorphism, transported by the
original coface parametrization. -/
theorem rootQuotient_coface (a : actualExterior T) :
    rootQuotientHomeomorph T ((rootActualRegions T).quotientMap (rootCoface T a.val)) =
      (rootStdRegions T).quotientMap (rootCoface T (designExteriorHomeomorph T a).val) := by
  have h := rootQuotient_exterior T ⟨rootCoface T a.val, rootCoface_mem_rootActualExterior T a.val a.2⟩
  rw [rootExteriorHomeomorph_coface T a] at h
  exact h

end Root

end Poincare4D.ActualResidualQuotient
