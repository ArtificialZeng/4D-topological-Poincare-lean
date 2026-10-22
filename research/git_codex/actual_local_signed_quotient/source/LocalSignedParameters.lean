import LocalSignedTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalSignedQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualPlumbingCollisionClassification
open DifferentialGeometry.Topology
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}
variable (G : CompatiblePlumbingData d S P) (i : P.representatives) (a r : ℝ) (ha : CutRadius G a)

/-- Actual separation, supplied by G rather than an extra certificate. -/
theorem rooms_separate {z : ℂ} (hL : dist z i.val.val.1 ≤ G.delta)
    (hR : dist z i.val.val.2 ≤ G.delta) : False := by
  have hn : (i,false) ≠ (i,true) := by intro h; exact Bool.false_ne_true (congrArg Prod.snd h)
  exact Set.disjoint_left.mp (actual_source_disjoint G hn) hL hR

theorem branchParameter_continuous (side : Bool) :
    Continuous (branchParameter G i a r ha side) := by
  have hb : Continuous (fun z : Tube a r => (center (i,side)+z.val.1,z.val.2)) :=
    (continuous_const.add (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact (hb.subtype_mk _).subtype_mk _

theorem branchParameter_injective (side : Bool) :
    Injective (branchParameter G i a r ha side) := by
  intro z w he
  have h := congrArg (fun p : LocalDomain G i a r => p.val.val) he
  change (center (i,side)+z.val.1,z.val.2) = (center (i,side)+w.val.1,w.val.2) at h
  have h1 := congrArg (fun p : ℂ × ℂ => p.1) h
  have h2 := congrArg (fun p : ℂ × ℂ => p.2) h
  apply Subtype.ext
  exact Prod.ext (add_left_cancel h1) h2

theorem parameters_ne (z w : Tube a r) :
    leftParameter G i a r ha z ≠ rightParameter G i a r ha w := by
  intro he
  have hb := congrArg (fun p : LocalDomain G i a r => p.val.val.1) he
  have hL : dist (i.val.val.1+z.val.1) i.val.val.1 ≤ G.delta := by
    simpa [dist_eq_norm] using z.property.1.trans ha.lt_delta.le
  have hR : dist (i.val.val.2+w.val.1) i.val.val.2 ≤ G.delta := by
    simpa [dist_eq_norm] using w.property.1.trans ha.lt_delta.le
  change i.val.val.1+z.val.1 = i.val.val.2+w.val.1 at hb
  rw [← hb] at hR
  exact rooms_separate G i hL hR

def parameterSum : Tube a r ⊕ Tube a r → LocalDomain G i a r :=
  Sum.elim (leftParameter G i a r ha) (rightParameter G i a r ha)

theorem parameterSum_continuous : Continuous (parameterSum G i a r ha) :=
  (branchParameter_continuous G i a r ha false).sumElim
    (branchParameter_continuous G i a r ha true)

theorem parameterSum_bijective : Bijective (parameterSum G i a r ha) := by
  constructor
  · intro p q he
    cases p with
    | inl p => cases q with
      | inl q => exact congrArg Sum.inl (branchParameter_injective G i a r ha false he)
      | inr q => exact False.elim (parameters_ne G i a r ha p q he)
    | inr p => cases q with
      | inl q => exact False.elim (parameters_ne G i a r ha q p he.symm)
      | inr q => exact congrArg Sum.inr (branchParameter_injective G i a r ha true he)
  · intro p
    have hw : ‖p.val.val.2‖ ≤ r/2 := mem_closedBall_zero_iff.mp p.val.property.2
    rcases p.property with hL | hR
    · let z : Tube a r := ⟨(p.val.val.1-i.val.val.1,p.val.val.2),
        ⟨by simpa [dist_eq_norm] using hL,hw⟩⟩
      refine ⟨Sum.inl z,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · change i.val.val.1+(p.val.val.1-i.val.val.1)=p.val.val.1
        abel
      · rfl
    · let z : Tube a r := ⟨(p.val.val.1-i.val.val.2,p.val.val.2),
        ⟨by simpa [dist_eq_norm] using hR,hw⟩⟩
      refine ⟨Sum.inr z,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · change i.val.val.2+(p.val.val.1-i.val.val.2)=p.val.val.1
        abel
      · rfl

/-- Two literal compact tubes parametrize exactly the original local domain. -/
def parameterHomeomorph : (Tube a r ⊕ Tube a r) ≃ₜ LocalDomain G i a r :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (parameterSum G i a r ha) (parameterSum_bijective G i a r ha))
    (parameterSum_continuous G i a r ha)

include ha in
theorem local_compact : CompactSpace (LocalDomain G i a r) :=
  (parameterHomeomorph G i a r ha).compactSpace

end Poincare4D.ActualLocalSignedQuotient
