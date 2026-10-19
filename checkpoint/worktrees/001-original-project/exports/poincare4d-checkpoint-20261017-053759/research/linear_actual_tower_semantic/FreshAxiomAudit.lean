import FiniteActualTower
import Poincare4D.AttachingMarkHomotopy
import Poincare4D.GlobalPlumbingFilling
import Poincare4D.ActualPlumbingAttachment

/-! A finite initial segment of a genuine linear signed plumbing tower.
Only the actual topological quotient and its last-child inclusion are
stored in the recursion. Compactness, separation, closed embeddings and
homotopy equivalences are proved from that recursion, never supplied as
fields of a tower model. No four-manifold or framing conclusion is made. -/

noncomputable section
set_option synthInstance.maxSize 2048

namespace Poincare4D.FiniteActualTower.Linear

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing

/-- The recursion records the actual quotient space and actual last-child
map. It stores no homotopy-type, generator, or nullity assertion. -/
def presentation (sign : ℕ → Bool) : (n : ℕ) → Σ Y : TopCat, C(Space (sign n), Y)
  | 0 => ⟨TopCat.of (Space (sign 0)), ContinuousMap.id _⟩
  | n + 1 =>
    let p := presentation sign n
    let f := p.2.comp (BoundaryTubeMarking.attachMapContinuous (sign n))
    ⟨TopCat.of (AdjunctionSpace (outerMark (sign (n + 1))) f),
      ⟨adjunctionCell (outerMark (sign (n + 1))) f,
        continuous_adjunctionCell (outerMark (sign (n + 1))) f⟩⟩

abbrev Stage (sign : ℕ → Bool) (n : ℕ) : Type := (presentation sign n).1

def lastInclusion (sign : ℕ → Bool) (n : ℕ) : C(Space (sign n), Stage sign n) :=
  (presentation sign n).2

def attachingMap (sign : ℕ → Bool) (n : ℕ) : C(OuterTorus, Stage sign n) :=
  (lastInclusion sign n).comp (BoundaryTubeMarking.attachMapContinuous (sign n))

def step (sign : ℕ → Bool) (n : ℕ) : C(Stage sign n, Stage sign (n + 1)) :=
  ⟨adjunctionLower (i := outerMark (sign (n + 1))) (attachingMap sign n),
    continuous_adjunctionLower (outerMark (sign (n + 1))) (attachingMap sign n)⟩

theorem lastInclusion_zero (sign : ℕ → Bool) (x : Space (sign 0)) :
    lastInclusion sign 0 x = x := rfl

theorem lastInclusion_succ (sign : ℕ → Bool) (n : ℕ) (x : Space (sign (n + 1))) :
    lastInclusion sign (n + 1) x = adjunctionCell (outerMark (sign (n + 1))) (attachingMap sign n) x := rfl

theorem attaching_coherence (sign : ℕ → Bool) (n : ℕ) (a : OuterTorus) :
    lastInclusion sign (n + 1) (outerMark (sign (n + 1)) a) = step sign n (attachingMap sign n a) :=
  adjunction_coherence (outerMark (sign (n + 1))) (attachingMap sign n) a

instance instCompactSpaceStage (sign : ℕ → Bool) (n : ℕ) : CompactSpace (Stage sign n) := by
  induction n with
  | zero => change CompactSpace (Space (sign 0)); infer_instance
  | succ n ih =>
    let : CompactSpace (Stage sign n) := ih
    change CompactSpace (AdjunctionSpace (outerMark (sign (n + 1))) (attachingMap sign n))
    exact (isQuotientMap_adjunctionMk (outerMark (sign (n + 1))) (attachingMap sign n)).surjective.compactSpace
      (continuous_adjunctionMk (outerMark (sign (n + 1))) (attachingMap sign n))

theorem stage_geometry (sign : ℕ → Bool) (n : ℕ) :
    T2Space (Stage sign n) ∧ IsClosedEmbedding (lastInclusion sign n) := by
  induction n with
  | zero =>
    change T2Space (Space (sign 0)) ∧ IsClosedEmbedding (ContinuousMap.id (Space (sign 0)))
    exact ⟨inferInstance, (Homeomorph.refl _).isClosedEmbedding⟩
  | succ n ih =>
    let : T2Space (Stage sign n) := ih.1
    have hi := isClosedEmbedding_outerMark (sign (n + 1))
    have hf : IsClosedEmbedding (attachingMap sign n) :=
      ih.2.comp (BoundaryTubeMarking.isClosedEmbedding_attachMap (sign n))
    have ht : T2Space (Stage sign (n + 1)) :=
      Manifold.Attachment.adjunction_t2Space (outerMark (sign (n + 1))) (attachingMap sign n)
        hi.injective hf.injective hi.continuous (attachingMap sign n).continuous
    let := ht
    exact ⟨ht, Manifold.Attachment.isClosedEmbedding_adjunctionCell
      (outerMark (sign (n + 1))) (attachingMap sign n)
        hi.injective hf.injective hi.continuous (attachingMap sign n).continuous⟩

instance instT2SpaceStage (sign : ℕ → Bool) (n : ℕ) : T2Space (Stage sign n) :=
  (stage_geometry sign n).1

theorem isClosedEmbedding_lastInclusion (sign : ℕ → Bool) (n : ℕ) :
    IsClosedEmbedding (lastInclusion sign n) := (stage_geometry sign n).2

theorem isClosedEmbedding_attachingMap (sign : ℕ → Bool) (n : ℕ) :
    IsClosedEmbedding (attachingMap sign n) :=
  (isClosedEmbedding_lastInclusion sign n).comp (BoundaryTubeMarking.isClosedEmbedding_attachMap (sign n))

theorem isClosedEmbedding_step (sign : ℕ → Bool) (n : ℕ) : IsClosedEmbedding (step sign n) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower (outerMark (sign (n + 1))) (attachingMap sign n)
    (isClosedEmbedding_outerMark (sign (n + 1))).injective (isClosedEmbedding_attachingMap sign n).injective
    (isClosedEmbedding_outerMark (sign (n + 1))).continuous (attachingMap sign n).continuous

/-- Each new child inclusion is derived to be an equivalence using the
actual collar and the preceding derived equivalence. -/
theorem exists_lastEquiv (sign : ℕ → Bool) (n : ℕ) :
    ∃ e : Space (sign n) ≃ₕ Stage sign n, e.toFun = lastInclusion sign n := by
  induction n with
  | zero => exact ⟨HomotopyEquiv.refl _, rfl⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    let e := (AttachingMarkHomotopy.attachingHomotopyEquiv (sign n)).trans d
    have he : e.toFun = attachingMap sign n := by
      ext a
      change d (BoundaryTubeMarking.attachMap (sign n) a) =
        lastInclusion sign n (BoundaryTubeMarking.attachMap (sign n) a)
      exact congrArg (fun f : C(Space (sign n), Stage sign n) => f (BoundaryTubeMarking.attachMap (sign n) a)) hd
    have hf : IsClosedEmbedding e.toFun := by
      rw [he]
      exact isClosedEmbedding_attachingMap sign n
    change ∃ q : Space (sign (n + 1)) ≃ₕ
        AdjunctionSpace (outerMark (sign (n + 1))) (attachingMap sign n),
      q.toFun = ⟨adjunctionCell (outerMark (sign (n + 1))) (attachingMap sign n),
        continuous_adjunctionCell (outerMark (sign (n + 1))) (attachingMap sign n)⟩
    rw [← he]
    refine ⟨CollaredPushout.childEquiv
      (ChildOuterCollarAbsorption.outerMap (sign (n + 1)))
      (ChildOuterCollarAbsorption.productCollar (sign (n + 1)))
      (GlobalPlumbingCollar.isClosedEmbedding_collar (sign (n + 1))).isEmbedding
      (GlobalPlumbingCollar.collar_zero (sign (n + 1)))
      (ChildOuterCollarAbsorption.isOpen_image_initial_strip (sign (n + 1))) e hf, ?_⟩
    ext b
    rfl

def lastEquiv (sign : ℕ → Bool) (n : ℕ) : Space (sign n) ≃ₕ Stage sign n :=
  (exists_lastEquiv sign n).choose

theorem lastEquiv_toFun (sign : ℕ → Bool) (n : ℕ) :
    (lastEquiv sign n).toFun = lastInclusion sign n := (exists_lastEquiv sign n).choose_spec

theorem lastEquiv_apply (sign : ℕ → Bool) (n : ℕ) (b : Space (sign n)) :
    lastEquiv sign n b = lastInclusion sign n b :=
  congrArg (fun f : C(Space (sign n), Stage sign n) => f b) (lastEquiv_toFun sign n)

def coreCircle (sign : ℕ → Bool) (n : ℕ) : C(loopCircle, Stage sign n) :=
  (lastInclusion sign n).comp (BoundaryPeriodicGenerator.spaceCircle (sign n))

def coreCircleEquiv (sign : ℕ → Bool) (n : ℕ) : loopCircle ≃ₕ Stage sign n :=
  (BoundaryPeriodicGenerator.coreCircleHomotopyEquiv (sign n)).trans (lastEquiv sign n)

theorem coreCircleEquiv_apply (sign : ℕ → Bool) (n : ℕ) (z : loopCircle) :
    coreCircleEquiv sign n z = coreCircle sign n z :=
  lastEquiv_apply sign n (BoundaryPeriodicGenerator.spaceCircle (sign n) z)

/-- The next actual protected attachment lies in the free part of the
last child, disjoint from the entire preceding stage image. -/
theorem disjoint_next_attachment_previous_stage (sign : ℕ → Bool) (n : ℕ) :
    Disjoint (range (attachingMap sign (n + 1))) (range (step sign n)) := by
  rw [disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨x, hx⟩
  obtain ⟨b, hb, _⟩ := (adjunction_cell_eq_lower_iff
    (outerMark (sign (n + 1))) (attachingMap sign n)
    (isClosedEmbedding_attachingMap sign n).injective
    (BoundaryTubeMarking.attachMap (sign (n + 1)) a) x).mp hx.symm
  exact BoundaryTubeMarking.attachMap_ne_outerMark (sign (n + 1)) a b hb.symm

def childCoreFilling (sign : ℕ → Bool) (n : ℕ) : C(ClosedCell 2, Stage sign (n + 1)) :=
  GlobalPlumbingFilling.attachedCoreFilling (sign (n + 1)) (attachingMap sign n)

theorem childCoreFilling_apply (sign : ℕ → Bool) (n : ℕ) (d : ClosedCell 2) :
    childCoreFilling sign n d = lastInclusion sign (n + 1)
      (GlobalPlumbingFilling.coreDisk (sign (n + 1)) d) := rfl

theorem childCoreFilling_boundary (sign : ℕ → Bool) (n : ℕ) (s : CellBoundary 2) :
    childCoreFilling sign n (cellBoundaryInclusion 2 s) =
      step sign n (coreCircle sign n (BoundaryTubeMarking.boundaryCircleHomeomorph s)) := by
  change GlobalPlumbingFilling.attachedCoreFilling (sign (n + 1)) (attachingMap sign n)
      (cellBoundaryInclusion 2 s) =
    adjunctionLower (i := outerMark (sign (n + 1))) (attachingMap sign n)
      (lastInclusion sign n (BoundaryPeriodicGenerator.spaceCircle (sign n)
        (BoundaryTubeMarking.boundaryCircleHomeomorph s)))
  rw [GlobalPlumbingFilling.attachedCoreFilling_boundary]
  change adjunctionLower (i := outerMark (sign (n + 1))) (attachingMap sign n)
    (lastInclusion sign n (BoundaryTubeMarking.attachMap (sign n)
      (GlobalPlumbingFilling.boundaryParameter s, GlobalPlumbingCore.normalZero))) = _
  rw [BoundaryTubeMarking.attachMap_core, BoundaryTubeMarking.boundaryCircleHomeomorph_apply]

theorem attachedBoundary_eq_coreCircle (sign : ℕ → Bool) (n : ℕ) :
    KinkyGeneratorFilling.attachedBoundary (outerMark (sign (n + 1))) (attachingMap sign n)
      GlobalPlumbingFilling.attachingCoreParameter =
      ((step sign n).comp (coreCircle sign n)).comp
        (BoundaryTubeMarking.boundaryCircleHomeomorph : C(CellBoundary 2, loopCircle)) := by
  ext s
  change adjunctionLower (i := outerMark (sign (n + 1))) (attachingMap sign n)
    (lastInclusion sign n (BoundaryTubeMarking.attachMap (sign n)
      (GlobalPlumbingFilling.boundaryParameter s, GlobalPlumbingCore.normalZero))) =
    adjunctionLower (i := outerMark (sign (n + 1))) (attachingMap sign n)
      (lastInclusion sign n (BoundaryPeriodicGenerator.spaceCircle (sign n)
        (BoundaryTubeMarking.boundaryCircleHomeomorph s)))
  rw [BoundaryTubeMarking.attachMap_core, BoundaryTubeMarking.boundaryCircleHomeomorph_apply]

theorem step_coreCircle_nullhomotopic (sign : ℕ → Bool) (n : ℕ) :
    ((step sign n).comp (coreCircle sign n)).Nullhomotopic := by
  have h := GlobalPlumbingFilling.attachedCore_nullhomotopic (sign (n + 1)) (attachingMap sign n)
  rw [attachedBoundary_eq_coreCircle] at h
  have hn := h.comp_left (BoundaryTubeMarking.boundaryCircleHomeomorph.symm : C(loopCircle, CellBoundary 2))
  have he : (((step sign n).comp (coreCircle sign n)).comp
      (BoundaryTubeMarking.boundaryCircleHomeomorph : C(CellBoundary 2, loopCircle))).comp
      (BoundaryTubeMarking.boundaryCircleHomeomorph.symm : C(loopCircle, CellBoundary 2)) =
      (step sign n).comp (coreCircle sign n) := by
    ext z
    change step sign n (coreCircle sign n (BoundaryTubeMarking.boundaryCircleHomeomorph
      (BoundaryTubeMarking.boundaryCircleHomeomorph.symm z))) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  exact Eq.mp (congrArg ContinuousMap.Nullhomotopic he) hn

theorem step_lastInclusion_nullhomotopic (sign : ℕ → Bool) (n : ℕ) :
    ((step sign n).comp (lastInclusion sign n)).Nullhomotopic := by
  apply BoundaryPeriodicGenerator.nullhomotopic_of_coreCircle_comp (sign n)
  simpa only [coreCircle, ContinuousMap.comp_assoc] using step_coreCircle_nullhomotopic sign n

/-- The previous whole stage is killed by the actual next child core;
the generator equivalence used here was derived above from the recursion. -/
theorem step_nullhomotopic (sign : ℕ → Bool) (n : ℕ) : (step sign n).Nullhomotopic := by
  let e := lastEquiv sign n
  obtain ⟨y, hy⟩ := (step_lastInclusion_nullhomotopic sign n).comp_left e.invFun
  refine ⟨y, ?_⟩
  have h := (Homotopic.refl (step sign n)).comp e.right_inv
  have he : e.toFun = lastInclusion sign n := lastEquiv_toFun sign n
  rw [he, ContinuousMap.comp_id] at h
  exact h.symm.trans (by simpa only [ContinuousMap.comp_assoc] using hy)

theorem step_kills_fundamentalGroup (sign : ℕ → Bool) (n : ℕ) (p : Stage sign n)
    (g : FundamentalGroup (Stage sign n) p) : FundamentalGroup.map (step sign n) p g = 1 :=
  fundamentalGroup_map_eq_one_of_nullhomotopic (step sign n) (step_nullhomotopic sign n) p g

end Poincare4D.FiniteActualTower.Linear

#print axioms Poincare4D.FiniteActualTower.Linear.presentation
#print axioms Poincare4D.FiniteActualTower.Linear.Stage
#print axioms Poincare4D.FiniteActualTower.Linear.lastInclusion
#print axioms Poincare4D.FiniteActualTower.Linear.attachingMap
#print axioms Poincare4D.FiniteActualTower.Linear.step
#print axioms Poincare4D.FiniteActualTower.Linear.lastInclusion_zero
#print axioms Poincare4D.FiniteActualTower.Linear.lastInclusion_succ
#print axioms Poincare4D.FiniteActualTower.Linear.attaching_coherence
#print axioms Poincare4D.FiniteActualTower.Linear.instCompactSpaceStage
#print axioms Poincare4D.FiniteActualTower.Linear.stage_geometry
#print axioms Poincare4D.FiniteActualTower.Linear.instT2SpaceStage
#print axioms Poincare4D.FiniteActualTower.Linear.isClosedEmbedding_lastInclusion
#print axioms Poincare4D.FiniteActualTower.Linear.isClosedEmbedding_attachingMap
#print axioms Poincare4D.FiniteActualTower.Linear.isClosedEmbedding_step
#print axioms Poincare4D.FiniteActualTower.Linear.exists_lastEquiv
#print axioms Poincare4D.FiniteActualTower.Linear.lastEquiv
#print axioms Poincare4D.FiniteActualTower.Linear.lastEquiv_toFun
#print axioms Poincare4D.FiniteActualTower.Linear.lastEquiv_apply
#print axioms Poincare4D.FiniteActualTower.Linear.coreCircle
#print axioms Poincare4D.FiniteActualTower.Linear.coreCircleEquiv
#print axioms Poincare4D.FiniteActualTower.Linear.coreCircleEquiv_apply
#print axioms Poincare4D.FiniteActualTower.Linear.disjoint_next_attachment_previous_stage
#print axioms Poincare4D.FiniteActualTower.Linear.childCoreFilling
#print axioms Poincare4D.FiniteActualTower.Linear.childCoreFilling_apply
#print axioms Poincare4D.FiniteActualTower.Linear.childCoreFilling_boundary
#print axioms Poincare4D.FiniteActualTower.Linear.attachedBoundary_eq_coreCircle
#print axioms Poincare4D.FiniteActualTower.Linear.step_coreCircle_nullhomotopic
#print axioms Poincare4D.FiniteActualTower.Linear.step_lastInclusion_nullhomotopic
#print axioms Poincare4D.FiniteActualTower.Linear.step_nullhomotopic
#print axioms Poincare4D.FiniteActualTower.Linear.step_kills_fundamentalGroup
