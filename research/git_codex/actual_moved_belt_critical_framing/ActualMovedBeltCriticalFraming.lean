import MovedBeltSourceFrame

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMovedBeltCriticalFraming
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport OriginalSmoothSphereTubes
open FramedSphereTransport ActualTubeParallelAmbientIsotopy ActualCommonLevelNext
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualCriticalBarrierFlow ActualCriticalSmoothComplementTransport
open CountableMorseSupplier ProperJointHandles ActualIsolatedCriticalValueGap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b c₂ cQ : ℝ}
  {R : RegularBand U g a b}
  (D₀ : OriginalMorseData U g f₀ f₁)
  (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
  (h₂ : c₂+(handleRadius D₂)^2/2∈Icc a b)
  (Dq : MorseChart 5 2 two_le_five cQ fiveModel g)
  (hQ : cQ-handleHeight Dq∈Icc a b)
  (B : SmoothTransportFamily U g hg a b R)

/-- The literal canonical outgoing image of the SAME moved belt has a true
whole-level normal quotient frame. The endpoint atlas and E are fixed by the
actual canonical producer, not chosen as convenient replacement structures. -/
def CanonicalMovedBeltFraming (a' : NormalBall (handleRadius D₂))
    {ρ : ℝ} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
    (Φ : ActualRadialExteriorFlow F)
    (upI : ∀w : FullLevel U g (cQ+handleHeight Dq/2),nativeModel.IsInteriorPoint w.val→
      ¬IsCriticalPointAt nativeModel g w.val)
    (upB : ∀x:P,g (bottom (U:Set P) x)=cQ+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:P=>g (bottom (U:Set P) z)) x)
    (upT : ∀x:U,g (top (U:Set P) x)=cQ+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:U=>g (top (U:Set P) z)) x) : Prop :=
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (cQ-handleHeight Dq)) :=
    actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ hQ)
      (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ)
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  let _ := actualFullLevel_isManifold U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  let E := canonicalComplementDiffeomorph hρ hρr Φ D₀
    (bandInteriorRegular R _ hQ) (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ) upI upB upT
  ∃hsource : ∀u,movedBeltAtNext D₂ h₂ Dq hQ B a' u∈
      levelComplementOpen Dq hρ hρr (cQ-handleHeight Dq),
    let e : CellBoundary 3→FullLevel U g (cQ+handleHeight Dq/2) :=
      fun u=>(E ⟨movedBeltAtNext D₂ h₂ Dq hQ B a' u,hsource u⟩).val
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e ∧ IsClosedEmbedding e ∧
      Nonempty (ContinuousNormalFrame e) ∧
      ∀u,(e u).val=Φ.flow (movedBeltAtNext D₂ h₂ Dq hQ B a' u).val
        ((cQ+handleHeight Dq/2)-(cQ-handleHeight Dq))

/-- Actual canonical E and actual source avoidance transport the source's
already-produced true frame through the inherited opens into the WHOLE target. -/
theorem canonicalMovedBeltFraming_of_avoidance (a' : NormalBall (handleRadius D₂))
    {ρ : ℝ} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
    (Φ : ActualRadialExteriorFlow F)
    (upI : ∀w : FullLevel U g (cQ+handleHeight Dq/2),nativeModel.IsInteriorPoint w.val→
      ¬IsCriticalPointAt nativeModel g w.val)
    (upB : ∀x:P,g (bottom (U:Set P) x)=cQ+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:P=>g (bottom (U:Set P) z)) x)
    (upT : ∀x:U,g (top (U:Set P) x)=cQ+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:U=>g (top (U:Set P) z)) x)
    (havoid : ∀u,(movedBeltAtNext D₂ h₂ Dq hQ B a' u).val∉
      closedChartBall Dq (barrierRadius Dq ρ)) :
    CanonicalMovedBeltFraming D₀ D₂ h₂ Dq hQ B a' hρ hρr Φ upI upB upT := by
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (cQ-handleHeight Dq)) :=
    actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ hQ)
      (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ)
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  let _ := actualFullLevel_isManifold U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  let E := canonicalComplementDiffeomorph hρ hρr Φ D₀
    (bandInteriorRegular R _ hQ) (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ) upI upB upT
  have hsource : ∀u,movedBeltAtNext D₂ h₂ Dq hQ B a' u∈
      levelComplementOpen Dq hρ hρr (cQ-handleHeight Dq) := havoid
  obtain ⟨hs,he,hn⟩ := framed_sphere_image_between_opens
    (levelComplementOpen Dq hρ hρr (cQ-handleHeight Dq))
    (levelComplementOpen Dq hρ hρr (cQ+handleHeight Dq/2)) E
    (movedBeltAtNext D₂ h₂ Dq hQ B a') (movedBeltAtNext_smooth D₂ h₂ Dq hQ B a')
    (movedBeltAtNext_closedEmbedding D₂ h₂ Dq hQ B a').injective hsource
    (movedBeltAtNext_frame D₂ h₂ Dq hQ B a')
  exact ⟨hsource,hs,he,hn,fun _=>rfl⟩

variable {a₀ b₀ : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Native upper-level regularity follows from the true singleton critical
slab condition and positive actual handle height; it is not an added premise. -/
theorem upper_native_regular_of_only
    (J : JointFamily U g f₀ f₁ a₀ b₀ N)
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a₀ b₀ ∧ IsCriticalPointAt nativeModel g x})
    (hkq : J.interior.k q=2)
    (hOnly : ∀x∈criticalSlab (indexTwoChart (J.interior.D q) hkq),
      IsCriticalPointAt nativeModel g x → x=q.val) :
    ∀x,g x=g q.val+handleHeight (indexTwoChart (J.interior.D q) hkq)/2 →
      ¬IsCriticalPointAt nativeModel g x := by
  let Dq := indexTwoChart (J.interior.D q) hkq
  intro x hx hc
  have hp : 0<handleHeight Dq := attachingHeight_pos Dq
  have hs : x∈criticalSlab Dq := by
    change g x∈Icc (g q.val-handleHeight Dq) (g q.val+handleHeight Dq/2)
    rw [hx]
    constructor
    · linarith
    · exact le_rfl
  have he := congrArg g (hOnly x hs hc)
  linarith

/-- Actual clearance, field, complete flow, canonical critical complement
map and WHOLE-target true normal frame are all produced internally for the
SAME moved belt. Only genuine prior-band and original critical-window data remain. -/
theorem exists_actual_moved_belt_critical_framing
    (J : JointFamily U g f₀ f₁ a₀ b₀ N)
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a₀ b₀ ∧ IsCriticalPointAt nativeModel g x})
    (hkq : J.interior.k q=2)
    (hQ : g q.val-handleHeight (indexTwoChart (J.interior.D q) hkq)∈Icc a b)
    (hOnly : ∀x∈criticalSlab (indexTwoChart (J.interior.D q) hkq),
      IsCriticalPointAt nativeModel g x → x=q.val)
    (hB : ∀x:P,f₀ x∈Icc (g q.val-handleHeight (indexTwoChart (J.interior.D q) hkq))
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hkq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U,f₁ x∈Icc (g q.val-handleHeight (indexTwoChart (J.interior.D q) hkq))
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hkq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    {ε : ℝ} (hε : 0<ε) :
    let Dq := indexTwoChart (J.interior.D q) hkq
    ∃a' : NormalBall (handleRadius D₂),‖a'.val‖<ε ∧ ‖a'.val‖<handleRadius D₂/4 ∧
      ∃ρ:ℝ,∃hρ:0<ρ,∃hρr:ρ<handleRadius Dq,
        ∃F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ),
          ∃Φ : ActualRadialExteriorFlow F,
            ∃upI : ∀w : FullLevel U g (g q.val+handleHeight Dq/2),nativeModel.IsInteriorPoint w.val→
                ¬IsCriticalPointAt nativeModel g w.val,
              ∃upB : ∀x:P,g (bottom (U:Set P) x)=g q.val+handleHeight Dq/2→
                  ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:P=>g (bottom (U:Set P) z)) x,
                ∃upT : ∀x:U,g (top (U:Set P) x)=g q.val+handleHeight Dq/2→
                    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:U=>g (top (U:Set P) z)) x,
                  CanonicalMovedBeltFraming D₀ D₂ h₂ Dq hQ B a' hρ hρr Φ upI upB upT := by
  let Dq := indexTwoChart (J.interior.D q) hkq
  let _ := bandLevelChartedSpace R hg (g q.val-handleHeight Dq) hQ
  obtain ⟨a',ha',har,_hc,ρ,hρ,hρr,_hbpos,_hblow,_hbup,_hbR,_hbs,_hbcomp,_hbclosed,havoid⟩ :=
    exists_actual_next_belt_barrier D₂ h₂ Dq hQ B hε
  obtain ⟨F,Φ,_hprotect⟩ := exists_joint_protected_critical_flow D₀ J q hkq hρ hρr hOnly hB hT
  have upI : ∀w : FullLevel U g (g q.val+handleHeight Dq/2),nativeModel.IsInteriorPoint w.val→
      ¬IsCriticalPointAt nativeModel g w.val :=
    fun w _=>upper_native_regular_of_only J q hkq hOnly w.val w.property
  have upB : ∀x:P,g (bottom (U:Set P) x)=g q.val+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:P=>g (bottom (U:Set P) z)) x := by
    intro x hx
    have hm : f₀ x∈Icc (g q.val-handleHeight Dq) (g q.val+handleHeight Dq/2) := by
      rw [←congrFun (original_bottom_restriction_eq D₀) x,hx]
      exact ⟨by linarith [attachingHeight_pos Dq],le_rfl⟩
    simpa only [original_bottom_restriction_eq D₀] using hB x hm
  have upT : ∀x:U,g (top (U:Set P) x)=g q.val+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:U=>g (top (U:Set P) z)) x := by
    intro x hx
    have hm : f₁ x∈Icc (g q.val-handleHeight Dq) (g q.val+handleHeight Dq/2) := by
      rw [←congrFun (original_top_restriction_eq D₀) x,hx]
      exact ⟨by linarith [attachingHeight_pos Dq],le_rfl⟩
    simpa only [original_top_restriction_eq D₀] using hT x hm
  refine ⟨a',ha',har,ρ,hρ,hρr,F,Φ,upI,upB,upT,?_⟩
  apply canonicalMovedBeltFraming_of_avoidance D₀ D₂ h₂ Dq hQ B a' hρ hρr Φ upI upB upT
  intro u
  exact fun hb=>Set.disjoint_left.mp havoid ⟨u,rfl⟩ hb

end Poincare4D.ActualMovedBeltCriticalFraming
