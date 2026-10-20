import ActualGluedHalfhandleHomotopy
import WholeHalfhandleRelativeCollapse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
variable {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
  {x | bottom (U:Set P) x ∈ retainedSet R m}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
  {x | top (U:Set P) x ∈ retainedSet R m}}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}

variable (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)

/-! ## The genuine root collapse as the actual branch homotopy input

DS145 consumes one arbitrary actual continuous branch homotopy per whole
half-handle, with the sole geometric law that the two feet are fixed.  We
instantiate that input with the genuinely compiled root model
`WholeHalfhandleRelativeCollapse.collapse`, which deforms the ENTIRE normal
closed disk of every whole half-handle and fixes both full feet and the
physical zero face.  No map, homotopy, inverse or certificate is added: the
only input is the model collapse. -/

/-- The actual branch homotopy at each whole half-handle is the genuine root
relative collapse `WholeHalfhandleRelativeCollapse.collapse`. -/
def modelBranchHomotopies : ActualBranchHomotopies F where
  H := fun s =>
    { toFun := fun p : I × WholeHalfHandleDomain (handleRadius F s) =>
        Poincare4D.WholeHalfhandleRelativeCollapse.collapse p.1 p.2
      continuous_toFun :=
        Poincare4D.WholeHalfhandleRelativeCollapse.continuous_collapse }
  foot_fixing := by
    intro s u z h
    rcases h with h | h
    · exact Poincare4D.WholeHalfhandleRelativeCollapse.collapse_fixed u z (Or.inl h)
    · exact Poincare4D.WholeHalfhandleRelativeCollapse.collapse_fixed u z
        (Or.inr (Or.inl h))

/-- The instantiated branch homotopy value at every actual whole half-handle,
time and whole parameter is literally the model collapse. -/
@[simp] theorem modelBranchHomotopies_H (s : Sum Ib Jt) (u : I)
    (z : WholeHalfHandleDomain (handleRadius F s)) :
    (modelBranchHomotopies F).H s (u, z) =
      Poincare4D.WholeHalfhandleRelativeCollapse.collapse u z :=
  rfl

/-- The actual relative collapse on the literal enlarged tail: DS145's glued map
specialised to the genuine root model collapse. -/
def actualCollapse : C(I × Enlarged F, Enlarged F) :=
  gluedMap F (modelBranchHomotopies F)

/-- Defining equation of the actual collapse: it is `gluedMap` at the actual
model branch homotopies, with no additional input. -/
theorem actualCollapse_eq :
    actualCollapse F = gluedMap F (modelBranchHomotopies F) := rfl

/-! ## Checkpoint 1: actual start and old-tail fixing on the actual tail -/

/-- The actual collapse starts at the identity of the literal enlarged tail. -/
theorem actualCollapse_start (y : Enlarged F) :
    actualCollapse F ((0 : I), y) = y := by
  have h0 : ∀ (s : Sum Ib Jt) (z : WholeHalfHandleDomain (handleRadius F s)),
      (modelBranchHomotopies F).H s ((0 : I), z) = z := by
    intro s z
    rw [modelBranchHomotopies_H]
    exact Poincare4D.WholeHalfhandleRelativeCollapse.collapse_start z
  exact gluedMap_start F (modelBranchHomotopies F) h0 y

/-- At every time the actual collapse fixes the actual inclusion point
`gluedOldPoint F a` of every old-tail point.  The point is the genuine subtype
point of the literal enlarged tail; the rewriting step uses the actual DS144
constructor equation `glueHomeomorph_mk_inl`. -/
theorem actualCollapse_old (u : I) (a : Aold R m) :
    actualCollapse F (u, gluedOldPoint F a) = gluedOldPoint F a := by
  change gluedMap F (modelBranchHomotopies F) (u, gluedOldPoint F a) = gluedOldPoint F a
  have hpt : gluedOldPoint F a =
      (glueHomeomorph F) (Quotient.mk (glueSetoid F) (Sum.inl a)) :=
    (glueHomeomorph_mk_inl (F := F) a).symm
  nth_rw 1 [hpt]
  exact gluedMap_old F (modelBranchHomotopies F) u a

/-- Literal ambient form of old-tail fixing. -/
@[simp] theorem actualCollapse_old_val (u : I) (a : Aold R m) :
    (actualCollapse F (u, gluedOldPoint F a)).val = a.val := by
  rw [actualCollapse_old]
  rfl

/-! ## Checkpoint 1 (continued): the actual branchpoint formula for every
time and every whole parameter -/

/-- At every time and every actual whole branchpoint, the actual collapse is
exactly the actual whole branch point of the model collapse.  This is the
literal point equation, obtained from DS145 `gluedMap_branch` and the actual
DS144 constructor equation `glueHomeomorph_mk_inr`. -/
theorem actualCollapse_branch (u : I) (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s)) :
    actualCollapse F (u, gluedBranchPoint F s z) =
      gluedBranchPoint F s
        (Poincare4D.WholeHalfhandleRelativeCollapse.collapse u z) := by
  change gluedMap F (modelBranchHomotopies F) (u, gluedBranchPoint F s z) =
    gluedBranchPoint F s (Poincare4D.WholeHalfhandleRelativeCollapse.collapse u z)
  have hpt : gluedBranchPoint F s z =
      (glueHomeomorph F) (Quotient.mk (glueSetoid F)
        (Sum.inr (⟨s, z⟩ : Σ s : Sum Ib Jt,
          WholeHalfHandleDomain (handleRadius F s)))) :=
    (glueHomeomorph_mk_inr (F := F) ⟨s, z⟩).symm
  nth_rw 1 [hpt]
  rw [gluedMap_branch]
  rfl

/-- The literal ambient value at every actual branchpoint is exactly the actual
whole map applied to the model collapse; all times `u`, all branches `s` and all
whole parameters `z`, not merely time zero. -/
@[simp] theorem actualCollapse_branch_val (u : I) (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s)) :
    (actualCollapse F (u, gluedBranchPoint F s z)).val =
      totalHandleMap F ⟨s, Poincare4D.WholeHalfhandleRelativeCollapse.collapse u z⟩ := by
  rw [actualCollapse_branch]
  rfl

/-- The normal label in the actual branch parameter formula is unchanged by the
model collapse.  This is the model law `collapse_normal` restricted to the
actual parameter formula `⟨s, collapse u z⟩`; the chart/gluing machinery never
assumes that an arbitrary chart preserves the physical clock. -/
theorem actualCollapse_branch_normal (u : I) (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s)) :
    (Poincare4D.WholeHalfhandleRelativeCollapse.collapse u z).1.2 = z.1.2 :=
  Poincare4D.WholeHalfhandleRelativeCollapse.collapse_normal u z

/-! ## The faithful relative target

The core is literally the old actual tail together with the actual physical
bottom and top traces inside the SAME enlarged tail.  The endpoints of `Aold`
are already included; the extra parts are exactly the finite physical base
traces produced by DS140.  This is not the entire ambient `W`. -/
def RelativeCore : Set (Enlarged F) :=
  {y | y.val ∈ Aold R m ∨
    y.val ∈ range (bottom (U:Set P)) ∨
    y.val ∈ range (top (U:Set P))}

/-- Members of the faithful core, unfolded to the actual ambient predicate. -/
theorem mem_relativeCore_iff (y : Enlarged F) :
    y ∈ RelativeCore F ↔
      (y.val ∈ Aold R m ∨
        y.val ∈ range (bottom (U:Set P)) ∨
        y.val ∈ range (top (U:Set P))) :=
  Iff.rfl

/-- A whole branch value on the physical bottom trace has zero normal
parameter.  The bottom branch reads the actual calibrated law `mem_bottom_iff`;
the top branch is impossible by the actual calibrated `not_bottom`, so no
arbitrary chart or physical-clock assumption is used. -/
theorem mem_bottom_imp_normal_zero (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s))
    (h : totalHandleMap F ⟨s, z⟩ ∈ range (bottom (U:Set P))) :
    (z.2 : ℝ) = 0 := by
  cases s with
  | inl i => exact ((F.Sb i).calibrated.mem_bottom_iff z).mp h
  | inr j => exact absurd h ((F.St j).calibrated.not_bottom z)

/-- A whole branch point with zero normal parameter lies on the actual physical
bottom trace for a bottom branch and on the actual physical top trace for a top
branch.  This is the constructive direction of the actual calibrated
`mem_bottom_iff` / `mem_top_iff`; no chart-level clock assumption is used. -/
theorem normal_zero_mem_trace (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s)) (hz : (z.2 : ℝ) = 0) :
    totalHandleMap F ⟨s, z⟩ ∈ range (bottom (U:Set P)) ∨
      totalHandleMap F ⟨s, z⟩ ∈ range (top (U:Set P)) := by
  cases s with
  | inl i => exact Or.inl (((F.Sb i).calibrated.mem_bottom_iff z).mpr hz)
  | inr j => exact Or.inr (((F.St j).calibrated.mem_top_iff z).mpr hz)

/-- A whole branch value on the physical top trace has zero normal parameter.
The top branch reads the actual calibrated law `mem_top_iff`; the bottom branch
is impossible by the actual calibrated `not_top`. -/
theorem mem_top_imp_normal_zero (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s))
    (h : totalHandleMap F ⟨s, z⟩ ∈ range (top (U:Set P))) :
    (z.2 : ℝ) = 0 := by
  cases s with
  | inl i => exact absurd h ((F.Sb i).calibrated.not_top z)
  | inr j => exact ((F.St j).calibrated.mem_top_iff z).mp h

/-! ## Checkpoint 2: the actual collapse fixes every point of the faithful core
at EVERY time -/

/-- Every point of the faithful relative core is fixed by the actual collapse at
every time.  Representatives are the genuine `Sum` representatives of the
actual gluing homeomorphism: the old case uses the actual old-tail law; the
whole case uses the actual calibrated trace laws and the model collapse law
`collapse_fixed`, whose right(right) branch is exactly the physical zero face. -/
theorem actualCollapse_core_fixed (u : I) {y : Enlarged F}
    (hy : y ∈ RelativeCore F) :
    actualCollapse F (u, y) = y := by
  obtain ⟨q, rfl⟩ := (glueHomeomorph F).surjective y
  revert hy
  refine Quotient.inductionOn q ?_
  intro x hy
  cases x with
  | inl a =>
      change actualCollapse F (u, gluedOldPoint F a) = gluedOldPoint F a
      exact actualCollapse_old F u a
  | inr p =>
      rcases p with ⟨s, z⟩
      change actualCollapse F (u, gluedBranchPoint F s z) =
        gluedBranchPoint F s z
      rw [mem_relativeCore_iff] at hy
      have hy' : totalHandleMap F ⟨s, z⟩ ∈ Aold R m ∨
          totalHandleMap F ⟨s, z⟩ ∈ range (bottom (U:Set P)) ∨
          totalHandleMap F ⟨s, z⟩ ∈ range (top (U:Set P)) := by
        simpa only [gluedBranchPoint, glueHomeomorph_mk_inr_val] using hy
      rcases hy' with hA | hB | hT
      · have hfoot : ((z.1.1 : ℝ) = 0 ∨ (z.1.1 : ℝ) = 1) :=
          (handle_mem_Aold_iff_foot F s z).mp hA
        rcases hfoot with hfoot | hfoot
        · rw [actualCollapse_branch,
            Poincare4D.WholeHalfhandleRelativeCollapse.collapse_fixed u z (Or.inl hfoot)]
        · rw [actualCollapse_branch,
            Poincare4D.WholeHalfhandleRelativeCollapse.collapse_fixed u z
              (Or.inr (Or.inl hfoot))]
      · have hz := mem_bottom_imp_normal_zero F s z hB
        rw [actualCollapse_branch,
          Poincare4D.WholeHalfhandleRelativeCollapse.collapse_fixed u z
            (Or.inr (Or.inr hz))]
      · have hz := mem_top_imp_normal_zero F s z hT
        rw [actualCollapse_branch,
          Poincare4D.WholeHalfhandleRelativeCollapse.collapse_fixed u z
            (Or.inr (Or.inr hz))]

/-! ## Checkpoint 2 (continued): the actual time-one map lands in the core -/

/-- A whole branchpoint after the model collapse at time one lies in the
faithful core.  This is an ACTUAL finite enlarged-tail conclusion: the model
`collapse_finish` output is transferred through the actual calibrated
`handle_mem_Aold_iff_foot`, `mem_bottom_iff` and `mem_top_iff`, not merely
observed on the model side. -/
theorem branchPoint_collapse_one_mem_core (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s)) :
    gluedBranchPoint F s
        (Poincare4D.WholeHalfhandleRelativeCollapse.collapse 1 z) ∈
      RelativeCore F := by
  rw [mem_relativeCore_iff]
  have hfin := Poincare4D.WholeHalfhandleRelativeCollapse.collapse_finish z
  rcases hfin with h0 | h1 | hz
  · exact Or.inl (by
      simpa only [gluedBranchPoint] using
        (handle_mem_Aold_iff_foot F s
          (Poincare4D.WholeHalfhandleRelativeCollapse.collapse 1 z)).mpr (Or.inl h0))
  · exact Or.inl (by
      simpa only [gluedBranchPoint] using
        (handle_mem_Aold_iff_foot F s
          (Poincare4D.WholeHalfhandleRelativeCollapse.collapse 1 z)).mpr (Or.inr h1))
  · exact Or.inr (by
      simpa only [gluedBranchPoint] using
        (normal_zero_mem_trace F s
          (Poincare4D.WholeHalfhandleRelativeCollapse.collapse 1 z) hz))

/-- The actual time-one collapse lands in the faithful relative core. -/
theorem actualCollapse_finish (y : Enlarged F) :
    actualCollapse F ((1 : I), y) ∈ RelativeCore F := by
  obtain ⟨q, rfl⟩ := (glueHomeomorph F).surjective y
  refine Quotient.inductionOn q ?_
  intro x
  cases x with
  | inl a =>
      change actualCollapse F ((1 : I), gluedOldPoint F a) ∈ RelativeCore F
      rw [actualCollapse_old, mem_relativeCore_iff]
      exact Or.inl a.2
  | inr p =>
      rcases p with ⟨s, z⟩
      change actualCollapse F ((1 : I), gluedBranchPoint F s z) ∈ RelativeCore F
      rw [actualCollapse_branch]
      exact branchPoint_collapse_one_mem_core F s z

/-! ## Checkpoint 3: the actual strong relative deformation retract data

These are the actual jointly continuous map together with the start, fixed and
final laws.  No new wrapper structure or final certificate is introduced: the
retraction is the time-one slice of the same actual map. -/

/-- The actual time-one retraction of the literal enlarged tail onto the
faithful core, as a genuine continuous map of the actual spaces. -/
def relativeRetraction : C(Enlarged F, RelativeCore F) where
  toFun y := ⟨actualCollapse F ((1 : I), y), actualCollapse_finish F y⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (actualCollapse F).continuous.comp
      ((continuous_const : Continuous (fun _ : Enlarged F => (1 : I))).prodMk
        continuous_id)

/-- The ambient value of the actual retraction is the actual time-one collapse. -/
@[simp] theorem relativeRetraction_coe (y : Enlarged F) :
    ((relativeRetraction F y : RelativeCore F) : Enlarged F) =
      actualCollapse F ((1 : I), y) := rfl

/-- The actual time-one collapse is the ambient value of the actual retraction. -/
theorem actualCollapse_one_eq_relativeRetraction (y : Enlarged F) :
    actualCollapse F ((1 : I), y) =
      ((relativeRetraction F y : RelativeCore F) : Enlarged F) := rfl

/-- The actual retraction fixes every point of the faithful core exactly, so the
retraction restricted to the core is the identity of the core. -/
theorem relativeRetraction_core (y : Enlarged F) (hy : y ∈ RelativeCore F) :
    relativeRetraction F y = ⟨y, hy⟩ := by
  apply Subtype.ext
  exact actualCollapse_core_fixed F (1 : I) hy

/-- Consequently the composition of the actual core inclusion with the actual
retraction is the identity of the core. -/
theorem relativeRetraction_inclusion_core (y : Enlarged F)
    (hy : y ∈ RelativeCore F) :
    ((relativeRetraction F y : RelativeCore F) : Enlarged F) = y :=
  congrArg Subtype.val (relativeRetraction_core F y hy)

/-- The actual collapse is jointly continuous on the whole product
`I × Enlarged F`. -/
theorem continuous_actualCollapse :
    Continuous (fun p : I × Enlarged F => actualCollapse F p) :=
  (actualCollapse F).continuous

end Poincare4D.ActualHalfhandleAdjunction
