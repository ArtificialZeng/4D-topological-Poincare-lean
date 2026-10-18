import Poincare4D.StandardFoldModel
import Poincare4D.StandardSliceCutBall

/-! Descent of a full marked cut-ball comparison to the independent dotted
complement. This generic consumer uses an actual ball homeomorphism and
same-parameter foot formula; their geometric construction is a separate
consumer, not an assumed conclusion about the final parent. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SliceFoldComparison
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open StandardFoldComparison

variable {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hr : 0 < r)
    (H : Ball4 ≃ₜ Ball4)
    (N : StandardDottedComplement.radialBody ε ≃ₜ FootParameters r)
    (hFeet : ∀ b p, H (StandardSliceCut.ballFeet hε hε1 b p) = standardFoot hr b (N p))

include hFeet in
theorem symm_feet (b : Bool) (q : FootParameters r) :
    H.symm (standardFoot hr b q) = StandardSliceCut.ballFeet hε hε1 b (N.symm q) := by
  apply H.injective
  rw [Homeomorph.apply_symm_apply, hFeet, Homeomorph.apply_symm_apply]

def representative : C(Ball4, StandardDottedComplement.Space ε) :=
  (StandardSliceCut.ballFold hε hε1).comp ⟨H.symm, H.symm.continuous⟩

include hFeet in
private theorem representative_relation (x y : Ball4) (h : foldRelation hr x y) :
    representative hε hε1 H x = representative hε hε1 H y := by
  rcases h with ⟨q, rfl, rfl⟩
  change StandardSliceCut.ballFold hε hε1 (H.symm _) =
    StandardSliceCut.ballFold hε hε1 (H.symm _)
  rw [symm_feet hε hε1 hr H N hFeet, symm_feet hε hε1 hr H N hFeet,
    StandardSliceCut.ballFold_feet, StandardSliceCut.ballFold_feet]
  exact StandardSliceCut.fold_feet hε (N.symm q)

def comparisonMap : C(StandardFoldComparison.Space hr, StandardDottedComplement.Space ε) :=
  ⟨Quot.lift (representative hε hε1 H)
      (representative_relation hε hε1 hr H N hFeet),
    continuous_quot_lift _ (representative hε hε1 H).continuous⟩

@[simp] theorem comparisonMap_projection (x : Ball4) :
    comparisonMap hε hε1 hr H N hFeet (projection hr x) =
      StandardSliceCut.ballFold hε hε1 (H.symm x) := rfl

theorem injective_comparisonMap : Function.Injective (comparisonMap hε hε1 hr H N hFeet) := by
  intro x y h
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  change StandardSliceCut.ballFold hε hε1 (H.symm a) =
    StandardSliceCut.ballFold hε hε1 (H.symm b) at h
  rcases (StandardSliceCut.ballFold_eq_iff hε hε1 _ _).mp h with he | ⟨p, he | he⟩
  · exact congrArg (projection hr) (H.symm.injective he)
  · have ha : a = standardFoot hr false (N p) := by
      rw [← hFeet]
      exact H.symm.injective (he.1.trans (Homeomorph.symm_apply_apply _ _).symm)
    have hb : b = standardFoot hr true (N p) := by
      rw [← hFeet]
      exact H.symm.injective (he.2.trans (Homeomorph.symm_apply_apply _ _).symm)
    exact Quot.sound ⟨N p, ha, hb⟩
  · have ha : a = standardFoot hr true (N p) := by
      rw [← hFeet]
      exact H.symm.injective (he.1.trans (Homeomorph.symm_apply_apply _ _).symm)
    have hb : b = standardFoot hr false (N p) := by
      rw [← hFeet]
      exact H.symm.injective (he.2.trans (Homeomorph.symm_apply_apply _ _).symm)
    exact (Quot.sound ⟨N p, hb, ha⟩).symm

theorem isQuotientMap_comparisonMap : IsQuotientMap (comparisonMap hε hε1 hr H N hFeet) :=
  (isQuotientMap_projection hr).of_comp_isQuotientMap
    ((StandardSliceCut.isQuotientMap_ballFold hε hε1).comp H.symm.isQuotientMap)

/-- The full actual fibers supply injectivity; no Hausdorffness or desired
standardness of the source quotient is imposed as an additional hypothesis. -/
def quotientHomeomorph : StandardFoldComparison.Space hr ≃ₜ StandardDottedComplement.Space ε :=
  IsHomeomorph.homeomorph (comparisonMap hε hε1 hr H N hFeet)
    ((isHomeomorph_iff_isQuotientMap_injective).mpr
      ⟨isQuotientMap_comparisonMap hε hε1 hr H N hFeet,
        injective_comparisonMap hε hε1 hr H N hFeet⟩)

@[simp] theorem quotientHomeomorph_projection (x : Ball4) :
    quotientHomeomorph hε hε1 hr H N hFeet (projection hr x) =
      StandardSliceCut.ballFold hε hε1 (H.symm x) := rfl

theorem quotientHomeomorph_fold (x : Ball4) :
    quotientHomeomorph hε hε1 hr H N hFeet (projection hr (H x)) =
      StandardSliceCut.ballFold hε hε1 x := by
  rw [quotientHomeomorph_projection, Homeomorph.symm_apply_apply]

variable (hr1 : r < 1) (hsmall : ε ^ 2 + r ^ 2 ≤ 1)
    (hTube : ∀ q, H (StandardSliceCut.ballTube hε hε1 hr hr1 hsmall q) = standardTube hr q)

include hTube in
theorem quotientHomeomorph_tube (t : I) (w : NormalDisk r) :
    quotientHomeomorph hε hε1 hr H N hFeet (modelTube hr (t,w)) =
      StandardDottedComplement.referenceTube hε hr hr1 hsmall (((t : ℝ) : loopCircle), w) := by
  change StandardSliceCut.ballFold hε hε1 (H.symm (standardTube hr (t,w))) = _
  rw [← hTube, Homeomorph.symm_apply_apply, StandardSliceCut.ballFold_tube]

include hTube in
theorem quotientHomeomorph_circleTube (θ : loopCircle) (w : NormalDisk r) :
    quotientHomeomorph hε hε1 hr H N hFeet (modelCircleTube hr (θ,w)) =
      StandardDottedComplement.referenceTube hε hr hr1 hsmall (θ,w) := by
  obtain ⟨t, ht⟩ := unitInterval_to_loopCircle_surjective θ
  change ((t : ℝ) : loopCircle) = θ at ht
  rw [← ht, modelCircleTube_interval,
    quotientHomeomorph_tube hε hε1 hr H N hFeet hr1 hsmall hTube]

end Poincare4D.SliceFoldComparison
