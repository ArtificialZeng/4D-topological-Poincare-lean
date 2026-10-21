import ExteriorStabilization

/-!
# CL-ACTUAL-DESIGN-COMPLEMENT: the exterior homeomorphism of the original nested design

Root dispatch `bce78d710`. This is the first infinite-stage comparison of the REGULAR EXTERIOR of the actual coattaching
design. It is built from the ORIGINAL `LevelTree`, `actPath` and `nodeEmbedding`, and from the proved finite family
`designMap` (CP2 `a22f5fa46`), through the reusable stabilization lemma `SupportedFamily.exteriorHomeomorph`.
No nullity, diameter decay, limit or extension input is used. Nothing is defined on the residual sets.

## Parameter terminal
- `actualTubes T D := ⋃ w, range (actPath T D w)`, `actualEnds T := ⋂ D, actualTubes T D`, and
  `standardEnds T := ⋂ D, stdTubes T D` are defined first.
- Closedness and nesting are DERIVED, and so is the image law `designMap T D '' actualTubes T D = stdTubes T D`, from
  the proved family.
- **`designExteriorHomeomorph T : actualExterior T ≃ₜ standardExterior T`** (the complements of the end sets):
  - the forward value is `designMap T D x` at EVERY depth `D` where `x` has escaped;
  - the inverse value is `(designMap T D)⁻¹ y` at every depth where `y` has escaped;
  - both inverse identities and both continuities hold, as do the exact finite exterior images;
  - the complete outer torus lies in the complement and is fixed pointwise;
  - after escape, the original tube-boundary markings `actPath T d w a ↦ stdPath T d w a` hold at all levels.

## Root boundary-sphere terminal
- The residual sets are intersections of the finite unions of `range (actualPoint T D w)`, where `actualPoint` is
  literally `nodeEmbedding T D w (cofaceParam _ a)`. The standard ones use `standardPoint`.
- The family is the explicit lift `rootMap T D` of `designMap T D` (`exists_lift`).
- **`rootExteriorHomeomorph T`**:
  - it has the same eventual forward and inverse formulas;
  - the WHOLE root attaching solid torus (`parentOuterN`, normal rim included) lies in the complement and is fixed
    pointwise;
  - on the coattaching solid torus it IS the parameter homeomorphism transported by the original coface
    parametrization (`rootExteriorHomeomorph_coface`);
  - after escape, the original root markings `actualPoint ↦ standardPoint` hold.

Not claimed: any extension across the residual sets, any convergence there, smoothness, a completed design,
six-stage reembedding, Casson standardness, Whitney/DET, a proper h-cobordism product, or Poincaré.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignComplement

open Set Metric Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)

/-! ## Parameter terminal -/

section Parameter

variable (T : LevelTree)

/-- The ACTUAL tubes of depth `D`: ranges of the original actual pattern paths. -/
def actualTubes (D : ℕ) : Set Parameters := ⋃ w : Vertex T D, range (actPath T D w)

/-- The actual residual set. -/
def actualEnds : Set Parameters := ⋂ D, actualTubes T D

/-- The standard residual set. -/
def standardEnds : Set Parameters := ⋂ D, stdTubes T D

/-- The exterior of the actual residual set. -/
def actualExterior : Set Parameters := (actualEnds T)ᶜ

/-- The exterior of the standard residual set. -/
def standardExterior : Set Parameters := (standardEnds T)ᶜ

theorem isClosed_actualTubes (D : ℕ) : IsClosed (actualTubes T D) :=
  isClosed_iUnion_of_finite fun w => (isCompact_range (continuous_actPath T D w)).isClosed

theorem isClosed_stdTubes (D : ℕ) : IsClosed (stdTubes T D) :=
  isClosed_iUnion_of_finite fun w => isClosed_stdTube T D w

theorem actualTubes_succ (D : ℕ) : actualTubes T (D + 1) ⊆ actualTubes T D := by
  intro x hx
  obtain ⟨w, a, rfl⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨(T.children D w).1, patternAct (T.sign D (T.children D w).1) (T.children D w).2 a, rfl⟩

theorem stdTubes_succ (D : ℕ) : stdTubes T (D + 1) ⊆ stdTubes T D := by
  intro x hx
  obtain ⟨w, a, rfl⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨(T.children D w).1, stdPattern (T.sign D (T.children D w).1) (T.children D w).2 a, rfl⟩

/-- **The actual finite family carries the actual tubes onto the standard ones** (from `designMap_design`). -/
theorem designMap_image_actualTubes (D : ℕ) : designMap T D '' actualTubes T D = stdTubes T D := by
  rw [actualTubes, image_iUnion]
  exact iUnion_congr fun w => (designMap_design T D).setwise D le_rfl w

/-- The actual supported family of the original design. -/
def designFamily : SupportedFamily Parameters Parameters where
  G := designMap T
  A := actualTubes T
  S := stdTubes T
  isClosed_A := isClosed_actualTubes T
  isClosed_S := isClosed_stdTubes T
  A_succ := actualTubes_succ T
  S_succ := stdTubes_succ T
  image := designMap_image_actualTubes T
  support := designMap_support T

/-- **The design exterior homeomorphism** of the original nested design. -/
def designExteriorHomeomorph : actualExterior T ≃ₜ standardExterior T :=
  (designFamily T).exteriorHomeomorph

/-- **Forward formula at EVERY escape depth.** -/
theorem designExteriorHomeomorph_apply (x : actualExterior T) (D : ℕ) (hx : x.val ∉ actualTubes T D) :
    (designExteriorHomeomorph T x).val = designMap T D x.val :=
  (designFamily T).exteriorHomeomorph_apply x D hx

/-- **Inverse formula at EVERY escape depth.** -/
theorem designExteriorHomeomorph_symm_apply (y : standardExterior T) (D : ℕ) (hy : y.val ∉ stdTubes T D) :
    ((designExteriorHomeomorph T).symm y).val = (designMap T D).symm y.val :=
  (designFamily T).exteriorHomeomorph_symm_apply y D hy

/-- **Each finite exterior goes exactly onto its standard finite exterior.** -/
theorem designExteriorHomeomorph_image (D : ℕ) :
    designExteriorHomeomorph T '' {x | x.val ∉ actualTubes T D} = {y | y.val ∉ stdTubes T D} :=
  (designFamily T).exteriorHomeomorph_image D

theorem stdTubes_one_interior (a : Parameters) (ha : a ∈ stdTubes T 1) : ‖(a.2 : ℂ)‖ < 2 := by
  obtain ⟨w, b, rfl⟩ := mem_iUnion.1 ha
  exact stdPath_succ_interior T 0 w b

/-- The outer torus is outside the actual depth-one tubes (derived from the finite family). -/
theorem boundaryP_not_mem_actualTubes_one (a : Parameters) (ha : a ∈ boundaryP) : a ∉ actualTubes T 1 := by
  intro hmem
  have himg : designMap T 1 a ∈ stdTubes T 1 := by
    rw [← designMap_image_actualTubes T 1]
    exact mem_image_of_mem _ hmem
  rw [(designMap_design T 1).outer a ha] at himg
  exact absurd ha (ne_of_lt (stdTubes_one_interior T a himg))

theorem boundaryP_not_mem_stdTubes_one (a : Parameters) (ha : a ∈ boundaryP) : a ∉ stdTubes T 1 :=
  fun h => absurd ha (ne_of_lt (stdTubes_one_interior T a h))

/-- The complete outer torus lies in the actual exterior. -/
theorem boundaryP_mem_actualExterior (a : Parameters) (ha : a ∈ boundaryP) : a ∈ actualExterior T :=
  fun h => boundaryP_not_mem_actualTubes_one T a ha (mem_iInter.1 h 1)

theorem boundaryP_mem_standardExterior (a : Parameters) (ha : a ∈ boundaryP) : a ∈ standardExterior T :=
  fun h => boundaryP_not_mem_stdTubes_one T a ha (mem_iInter.1 h 1)

/-- **The complete outer torus is fixed pointwise.** -/
theorem designExteriorHomeomorph_outer (a : Parameters) (ha : a ∈ boundaryP) :
    designExteriorHomeomorph T ⟨a, boundaryP_mem_actualExterior T a ha⟩ =
      ⟨a, boundaryP_mem_standardExterior T a ha⟩ :=
  Subtype.ext ((designExteriorHomeomorph_apply T _ 1 (boundaryP_not_mem_actualTubes_one T a ha)).trans
    ((designMap_design T 1).outer a ha))

/-- The boundary torus of an actual tube escapes at the next depth (derived from the finite family). -/
theorem actualMarking_not_mem (d : ℕ) (w : Vertex T d) (a : Parameters) (ha : a ∈ boundaryP) :
    actPath T d w a ∉ actualTubes T (d + 1) := by
  intro hmem
  have himg : designMap T (d + 1) (actPath T d w a) ∈ stdTubes T (d + 1) := by
    rw [← designMap_image_actualTubes T (d + 1)]
    exact mem_image_of_mem _ hmem
  rw [(designMap_design T (d + 1)).marking d (Nat.le_succ d) w a ha] at himg
  obtain ⟨w', hw'⟩ := mem_iUnion.1 himg
  exact boundary_not_mem_deeper T d 0 w w' a ha hw'

theorem actualMarking_mem (d : ℕ) (w : Vertex T d) (a : Parameters) (ha : a ∈ boundaryP) :
    actPath T d w a ∈ actualExterior T :=
  fun h => actualMarking_not_mem T d w a ha (mem_iInter.1 h (d + 1))

/-- **The original tube-boundary markings at every level, after their escape.** -/
theorem designExteriorHomeomorph_marking (d : ℕ) (w : Vertex T d) (a : Parameters) (ha : a ∈ boundaryP) :
    (designExteriorHomeomorph T ⟨actPath T d w a, actualMarking_mem T d w a ha⟩).val = stdPath T d w a :=
  (designExteriorHomeomorph_apply T _ (d + 1) (actualMarking_not_mem T d w a ha)).trans
    ((designMap_design T (d + 1)).marking d (Nat.le_succ d) w a ha)

end Parameter

/-! ## Root boundary-sphere terminal -/

section Root

variable (T : LevelTree)

/-- The original coface parametrization of the root's coattaching solid torus. -/
abbrev rootCoface (a : Parameters) : BoundarySphere (rootN T) := (cofaceMap (rootN T) a).1

theorem injective_rootCoface : Injective (rootCoface T) :=
  fun _ _ h => injective_cofaceMap _ (Subtype.ext h)

theorem continuous_rootCoface : Continuous (rootCoface T) :=
  continuous_subtype_val.comp (continuous_cofaceMap _)

/-- **The explicit root family**: the lift of `designMap T D` to the root boundary sphere. -/
def rootMap (D : ℕ) : BoundarySphere (rootN T) ≃ₜ BoundarySphere (rootN T) :=
  Classical.choose (exists_lift (rootN T) (designMap T D) (designMap_design T D).outer)

theorem rootMap_attach (D : ℕ) (x : BoundarySphere (rootN T))
    (hx : ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootN T)) : rootMap T D x = x :=
  (Classical.choose_spec (exists_lift (rootN T) (designMap T D) (designMap_design T D).outer)).1 x hx

theorem rootMap_coface (D : ℕ) (a : Parameters) : rootMap T D (rootCoface T a) = rootCoface T (designMap T D a) :=
  (Classical.choose_spec (exists_lift (rootN T) (designMap T D) (designMap_design T D).outer)).2 a

/-- The ORIGINAL actual tubes of depth `D` in the root boundary sphere: `actualPoint` is literally
`nodeEmbedding T D w (cofaceParam _ a)`. -/
def rootActualTubes (D : ℕ) : Set (BoundarySphere (rootN T)) := ⋃ w : Vertex T D, range (actualPoint T D w)

/-- The standard tubes of depth `D` in the root boundary sphere. -/
def rootStdTubes (D : ℕ) : Set (BoundarySphere (rootN T)) := ⋃ w : Vertex T D, range (standardPoint T D w)

/-- The actual residual set in the root boundary sphere. -/
def rootActualEnds : Set (BoundarySphere (rootN T)) := ⋂ D, rootActualTubes T D

/-- The standard residual set in the root boundary sphere. -/
def rootStdEnds : Set (BoundarySphere (rootN T)) := ⋂ D, rootStdTubes T D

/-- The exterior of the actual residual set. -/
def rootActualExterior : Set (BoundarySphere (rootN T)) := (rootActualEnds T)ᶜ

/-- The exterior of the standard residual set. -/
def rootStdExterior : Set (BoundarySphere (rootN T)) := (rootStdEnds T)ᶜ

theorem rootActualTubes_eq (D : ℕ) : rootActualTubes T D = rootCoface T '' actualTubes T D := by
  rw [rootActualTubes, actualTubes, image_iUnion]
  refine iUnion_congr fun w => ?_
  rw [← range_comp]
  exact congrArg range (funext (actualPoint_eq T D w))

theorem rootStdTubes_eq (D : ℕ) : rootStdTubes T D = rootCoface T '' stdTubes T D := by
  rw [rootStdTubes, stdTubes, image_iUnion]
  refine iUnion_congr fun w => ?_
  rw [← range_comp]
  rfl

theorem rootCoface_mem_rootActualTubes_iff (D : ℕ) (a : Parameters) :
    rootCoface T a ∈ rootActualTubes T D ↔ a ∈ actualTubes T D := by
  rw [rootActualTubes_eq]
  exact (injective_rootCoface T).mem_set_image

theorem rootCoface_mem_rootStdTubes_iff (D : ℕ) (a : Parameters) :
    rootCoface T a ∈ rootStdTubes T D ↔ a ∈ stdTubes T D := by
  rw [rootStdTubes_eq]
  exact (injective_rootCoface T).mem_set_image

theorem isClosed_rootActualTubes (D : ℕ) : IsClosed (rootActualTubes T D) := by
  rw [rootActualTubes_eq]
  exact ((isClosed_actualTubes T D).isCompact.image (continuous_rootCoface T)).isClosed

theorem isClosed_rootStdTubes (D : ℕ) : IsClosed (rootStdTubes T D) := by
  rw [rootStdTubes_eq]
  exact ((isClosed_stdTubes T D).isCompact.image (continuous_rootCoface T)).isClosed

theorem rootActualTubes_succ (D : ℕ) : rootActualTubes T (D + 1) ⊆ rootActualTubes T D := by
  rw [rootActualTubes_eq, rootActualTubes_eq]
  exact image_mono (actualTubes_succ T D)

theorem rootStdTubes_succ (D : ℕ) : rootStdTubes T (D + 1) ⊆ rootStdTubes T D := by
  rw [rootStdTubes_eq, rootStdTubes_eq]
  exact image_mono (stdTubes_succ T D)

theorem rootMap_comp (D : ℕ) : ⇑(rootMap T D) ∘ rootCoface T = rootCoface T ∘ ⇑(designMap T D) :=
  funext (rootMap_coface T D)

theorem rootMap_image (D : ℕ) : rootMap T D '' rootActualTubes T D = rootStdTubes T D := by
  rw [rootActualTubes_eq, rootStdTubes_eq, ← image_comp, rootMap_comp, image_comp, designMap_image_actualTubes]

theorem rootMap_support (D : ℕ) (y : BoundarySphere (rootN T)) (hy : y ∉ rootStdTubes T D) :
    rootMap T (D + 1) ((rootMap T D).symm y) = y := by
  rcases y.2 with hb | hn
  · rw [(Homeomorph.symm_apply_eq _).2 (rootMap_attach T D y hb).symm, rootMap_attach T (D + 1) y hb]
  · set c := cofaceInv (rootN T) ⟨y, hn⟩ with hcdef
    have hyc : y = rootCoface T c := (congrArg Subtype.val (cofaceMap_cofaceInv _ ⟨y, hn⟩)).symm
    have hcoff : c ∉ stdTubes T D := by
      intro h
      apply hy
      rw [hyc]
      exact (rootCoface_mem_rootStdTubes_iff T D c).2 h
    have hsymm : (rootMap T D).symm y = rootCoface T ((designMap T D).symm c) := by
      rw [Homeomorph.symm_apply_eq, rootMap_coface, Homeomorph.apply_symm_apply, hyc]
    rw [hsymm, rootMap_coface, designMap_support T D c hcoff, hyc]

/-- The actual supported family of the original design in the root boundary sphere. -/
def rootFamily : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)) where
  G := rootMap T
  A := rootActualTubes T
  S := rootStdTubes T
  isClosed_A := isClosed_rootActualTubes T
  isClosed_S := isClosed_rootStdTubes T
  A_succ := rootActualTubes_succ T
  S_succ := rootStdTubes_succ T
  image := rootMap_image T
  support := rootMap_support T

/-- **The root boundary-sphere exterior homeomorphism** of the original nested design. -/
def rootExteriorHomeomorph : rootActualExterior T ≃ₜ rootStdExterior T :=
  (rootFamily T).exteriorHomeomorph

/-- **Forward formula at EVERY escape depth**, in the root boundary sphere. -/
theorem rootExteriorHomeomorph_apply (x : rootActualExterior T) (D : ℕ) (hx : x.val ∉ rootActualTubes T D) :
    (rootExteriorHomeomorph T x).val = rootMap T D x.val :=
  (rootFamily T).exteriorHomeomorph_apply x D hx

/-- **Inverse formula at EVERY escape depth**, in the root boundary sphere. -/
theorem rootExteriorHomeomorph_symm_apply (y : rootStdExterior T) (D : ℕ) (hy : y.val ∉ rootStdTubes T D) :
    ((rootExteriorHomeomorph T).symm y).val = (rootMap T D).symm y.val :=
  (rootFamily T).exteriorHomeomorph_symm_apply y D hy

theorem rootExteriorHomeomorph_image (D : ℕ) :
    rootExteriorHomeomorph T '' {x | x.val ∉ rootActualTubes T D} = {y | y.val ∉ rootStdTubes T D} :=
  (rootFamily T).exteriorHomeomorph_image D

/-- The attaching solid torus misses the actual depth-one tubes. -/
theorem attach_not_mem_rootActualTubes_one (x : BoundarySphere (rootN T))
    (hx : ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootN T)) :
    x ∉ rootActualTubes T 1 := by
  rw [rootActualTubes_eq]
  rintro ⟨a, ha, rfl⟩
  exact boundaryP_not_mem_actualTubes_one T a (boundaryP_of_cofaceBase (rootN T) a hx) ha

theorem attach_not_mem_rootStdTubes_one (x : BoundarySphere (rootN T))
    (hx : ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootN T)) :
    x ∉ rootStdTubes T 1 := by
  rw [rootStdTubes_eq]
  rintro ⟨a, ha, rfl⟩
  exact boundaryP_not_mem_stdTubes_one T a (boundaryP_of_cofaceBase (rootN T) a hx) ha

/-- The whole attaching solid torus lies in the actual exterior. -/
theorem attach_mem_rootActualExterior (x : BoundarySphere (rootN T))
    (hx : ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootN T)) :
    x ∈ rootActualExterior T :=
  fun h => attach_not_mem_rootActualTubes_one T x hx (mem_iInter.1 h 1)

theorem attach_mem_rootStdExterior (x : BoundarySphere (rootN T))
    (hx : ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootN T)) :
    x ∈ rootStdExterior T :=
  fun h => attach_not_mem_rootStdTubes_one T x hx (mem_iInter.1 h 1)

/-- **The WHOLE root attaching solid torus is fixed pointwise** by the exterior homeomorphism. -/
theorem rootExteriorHomeomorph_attach (x : BoundarySphere (rootN T))
    (hx : ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootN T)) :
    rootExteriorHomeomorph T ⟨x, attach_mem_rootActualExterior T x hx⟩ = ⟨x, attach_mem_rootStdExterior T x hx⟩ :=
  Subtype.ext ((rootExteriorHomeomorph_apply T _ 1 (attach_not_mem_rootActualTubes_one T x hx)).trans
    (rootMap_attach T 1 x hx))

theorem parentOuterN_base (p : FiniteKinkPorts.OuterTorus (rootN T)) :
    ‖(((parentOuterN p).1 : CompactHandle (rootN T)).1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootN T) :=
  mem_sphere_zero_iff_norm.1 p.1.2

/-- **The complete original parent outer torus `parentOuterN`** (normal rim included) lies in the exterior and is
fixed pointwise. -/
theorem rootExteriorHomeomorph_parentOuter (p : FiniteKinkPorts.OuterTorus (rootN T)) :
    rootExteriorHomeomorph T ⟨parentOuterN p, attach_mem_rootActualExterior T _ (parentOuterN_base T p)⟩ =
      ⟨parentOuterN p, attach_mem_rootStdExterior T _ (parentOuterN_base T p)⟩ :=
  rootExteriorHomeomorph_attach T _ (parentOuterN_base T p)

theorem rootCoface_mem_rootActualExterior (a : Parameters) (ha : a ∈ actualExterior T) :
    rootCoface T a ∈ rootActualExterior T := by
  intro h
  apply ha
  exact mem_iInter.2 fun D => (rootCoface_mem_rootActualTubes_iff T D a).1 (mem_iInter.1 h D)

theorem rootCoface_mem_rootStdExterior (a : Parameters) (ha : a ∈ standardExterior T) :
    rootCoface T a ∈ rootStdExterior T := by
  intro h
  apply ha
  exact mem_iInter.2 fun D => (rootCoface_mem_rootStdTubes_iff T D a).1 (mem_iInter.1 h D)

/-- **On the coattaching solid torus, the root exterior homeomorphism is the parameter design exterior homeomorphism,
transported by the original coface parametrization.** -/
theorem rootExteriorHomeomorph_coface (a : actualExterior T) :
    rootExteriorHomeomorph T ⟨rootCoface T a.val, rootCoface_mem_rootActualExterior T a.val a.2⟩ =
      ⟨rootCoface T (designExteriorHomeomorph T a).val,
        rootCoface_mem_rootStdExterior T _ (designExteriorHomeomorph T a).2⟩ := by
  obtain ⟨D, hD⟩ := (designFamily T).exists_escape a
  apply Subtype.ext
  rw [rootExteriorHomeomorph_apply T _ D (fun h => hD ((rootCoface_mem_rootActualTubes_iff T D a.val).1 h))]
  show rootMap T D (rootCoface T a.val) = rootCoface T (designExteriorHomeomorph T a).val
  rw [rootMap_coface, designExteriorHomeomorph_apply T a D hD]

theorem actualPoint_not_mem_deeper (d : ℕ) (w : Vertex T d) (a : Parameters) (ha : a ∈ boundaryP) :
    actualPoint T d w a ∉ rootActualTubes T (d + 1) := by
  intro h
  rw [actualPoint_eq] at h
  exact actualMarking_not_mem T d w a ha ((rootCoface_mem_rootActualTubes_iff T (d + 1) _).1 h)

theorem actualPoint_mem_exterior (d : ℕ) (w : Vertex T d) (a : Parameters) (ha : a ∈ boundaryP) :
    actualPoint T d w a ∈ rootActualExterior T :=
  fun h => actualPoint_not_mem_deeper T d w a ha (mem_iInter.1 h (d + 1))

/-- **The original root markings at every level, after their escape**: the boundary torus of every original tube
`nodeEmbedding T d w (cofaceParam _ a)` goes onto that of its standard tube. -/
theorem rootExteriorHomeomorph_marking (d : ℕ) (w : Vertex T d) (a : Parameters) (ha : a ∈ boundaryP) :
    (rootExteriorHomeomorph T ⟨actualPoint T d w a, actualPoint_mem_exterior T d w a ha⟩).val =
      standardPoint T d w a := by
  rw [rootExteriorHomeomorph_apply T _ (d + 1) (actualPoint_not_mem_deeper T d w a ha)]
  show rootMap T (d + 1) (actualPoint T d w a) = rootCoface T (stdPath T d w a)
  rw [actualPoint_eq]
  show rootMap T (d + 1) (rootCoface T (actPath T d w a)) = rootCoface T (stdPath T d w a)
  rw [rootMap_coface, (designMap_design T (d + 1)).marking d (Nat.le_succ d) w a ha]

end Root

end Poincare4D.ActualDesignComplement
