import OriginalMovedBeltCriticalFraming
import SmoothTubeRestriction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMovedBeltCriticalTube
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
open ActualMovedBeltCriticalFraming ActualNormalTubeObstacleAvoidance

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

/-- SAME original full band tube after SAME actual time-one ambient move. -/
def movedBeltWholeTubeOpen (a' : NormalBall (handleRadius D₂)) :
    let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
    Opens (FullLevel U g (cQ-handleHeight Dq)) := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
  exact transportedTubeOpen (actualBandAmbientBeltDiffeomorph D₂ h₂ B _ hQ a' 1)
    (transportedTubeOpen (B.maps _ h₂ _ hQ) (beltTubeOpen U g D₂))

def movedBeltWholeTube (a' : NormalBall (handleRadius D₂)) :
    let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
    NormalSphereProduct (handleRadius D₂) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯
      movedBeltWholeTubeOpen D₂ h₂ Dq hQ B a' := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
  exact transportedTubeDiffeomorph (actualBandAmbientBeltDiffeomorph D₂ h₂ B _ hQ a' 1)
    (transportedTubeOpen (B.maps _ h₂ _ hQ) (beltTubeOpen U g D₂)) (bandBeltTube D₂ h₂ B _ hQ)

theorem movedBeltWholeTube_zero (a' : NormalBall (handleRadius D₂)) (u : CellBoundary 3) :
    let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
    (movedBeltWholeTube D₂ h₂ Dq hQ B a' (⟨0,by simpa using beltNormalRadius_pos D₂⟩,u)).val=
      movedBeltAtNext D₂ h₂ Dq hQ B a' u := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
  change actualBandAmbientBeltDiffeomorph D₂ h₂ B _ hQ a' 1
    ((bandBeltTube D₂ h₂ B _ hQ) (⟨0,_⟩,u)).val=_
  have h := congrFun (bandBeltTube_zero_section D₂ h₂ B _ hQ) u
  change ((bandBeltTube D₂ h₂ B _ hQ) (⟨0,_⟩,u)).val=bandBeltSphere D₂ h₂ B _ hQ u at h
  rw [h]
  rfl

/-- The actual outgoing whole normal tube, with the SAME zero sphere/frame,
unchanged source normal coordinates and SAME canonical critical map. -/
def CanonicalMovedBeltFullTube (a' : NormalBall (handleRadius D₂))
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
  let _ := actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ hQ)
    (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ)
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  let _ := actualFullLevel_isManifold U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  let Q := movedBeltWholeTubeOpen D₂ h₂ Dq hQ B a'
  let T := movedBeltWholeTube D₂ h₂ Dq hQ B a'
  let O := levelComplementOpen Dq hρ hρr (cQ-handleHeight Dq)
  let E := canonicalComplementDiffeomorph hρ hρr Φ D₀
    (bandInteriorRegular R _ hQ) (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ) upI upB upT
  ∃hsource : ∀u,movedBeltAtNext D₂ h₂ Dq hQ B a' u∈O,
    let e : CellBoundary 3→FullLevel U g (cQ+handleHeight Dq/2) :=
      fun u=>(E ⟨movedBeltAtNext D₂ h₂ Dq hQ B a' u,hsource u⟩).val
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e ∧ IsClosedEmbedding e ∧
      Nonempty (ContinuousNormalFrame e) ∧
      (∀u,(e u).val=Φ.flow (movedBeltAtNext D₂ h₂ Dq hQ B a' u).val
        ((cQ+handleHeight Dq/2)-(cQ-handleHeight Dq))) ∧
      ∃δ : ℝ,∃hδ : 0<δ,∃hδr : δ<handleRadius D₂,
        ∃hprotect : ∀w : NormalSphereProduct (handleRadius D₂),‖w.1.val‖≤δ → (T w).val∈O,
          ∃Oout : Opens (FullLevel U g (cQ+handleHeight Dq/2)),
            ∃Tout : NormalSphereProduct δ ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Oout,
              (∀u,(Tout (⟨0,by simpa using hδ⟩,u)).val=e u) ∧
              (∀w,(Tout w).val=
                (E ⟨(T (smallNormalInclusion hδr.le w)).val,
                  hprotect _ w.1.property.le⟩).val) ∧
              (∀w,(Tout w).val.val=Φ.flow
                (T (smallNormalInclusion hδr.le w)).val.val
                ((cQ+handleHeight Dq/2)-(cQ-handleHeight Dq))) ∧
              ∀w,((Tout w).val.val∈range (bottom (U:Set P)) ↔
                (T (smallNormalInclusion hδr.le w)).val.val∈range (bottom (U:Set P))) ∧
                ((Tout w).val.val∈range (top (U:Set P)) ↔
                (T (smallNormalInclusion hδr.le w)).val.val∈range (top (U:Set P)))

/-- Compact zero section clearance produces an independent closed normal-disk
radius. Restrict the OLD full tube smoothly, then apply the already fixed E. -/
theorem canonicalMovedBeltFullTube_of_framing (a' : NormalBall (handleRadius D₂))
    {ρ : ℝ} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
    (Φ : ActualRadialExteriorFlow F)
    (upI : ∀w : FullLevel U g (cQ+handleHeight Dq/2),nativeModel.IsInteriorPoint w.val→
      ¬IsCriticalPointAt nativeModel g w.val)
    (upB : ∀x:P,g (bottom (U:Set P) x)=cQ+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:P=>g (bottom (U:Set P) z)) x)
    (upT : ∀x:U,g (top (U:Set P) x)=cQ+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:U=>g (top (U:Set P) z)) x)
    (hframe : CanonicalMovedBeltFraming D₀ D₂ h₂ Dq hQ B a' hρ hρr Φ upI upB upT) :
    CanonicalMovedBeltFullTube D₀ D₂ h₂ Dq hQ B a' hρ hρr Φ upI upB upT := by
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
  let _ := actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ hQ)
    (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ)
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  let _ := actualFullLevel_isManifold U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  let Q := movedBeltWholeTubeOpen D₂ h₂ Dq hQ B a'
  let T := movedBeltWholeTube D₂ h₂ Dq hQ B a'
  let O := levelComplementOpen Dq hρ hρr (cQ-handleHeight Dq)
  let V := levelComplementOpen Dq hρ hρr (cQ+handleHeight Dq/2)
  let E := canonicalComplementDiffeomorph hρ hρr Φ D₀
    (bandInteriorRegular R _ hQ) (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ) upI upB upT
  obtain ⟨hsource,hs,he,hn,hflow⟩ := hframe
  let K : Set (FullLevel U g (cQ-handleHeight Dq)) :=
    Subtype.val ⁻¹' closedChartBall Dq (barrierRadius Dq ρ)
  have hK : IsClosed K := (closedChartBall_closed Dq
    (barrierRadius_lt_chart_radii Dq hρ hρr).1.le).preimage continuous_subtype_val
  have hzero (u : CellBoundary 3) : (T (⟨0,by simpa using beltNormalRadius_pos D₂⟩,u)).val∉K := by
    change (movedBeltWholeTube D₂ h₂ Dq hQ B a' (⟨0,_⟩,u)).val∉K
    rw [movedBeltWholeTube_zero]
    exact hsource u
  obtain ⟨η,hη,hηr,havoid⟩ := exists_uniform_normal_radius (beltNormalRadius_pos D₂)
    (fun w=>(T w).val) ((contMDiff_subtype_val (U:=Q)).comp T.contMDiff).continuous K hK hzero
  let δ := η/2
  have hδ : 0<δ := half_pos hη
  have hδr : δ<handleRadius D₂ := (half_lt_self hη).trans_le hηr
  have hprotect : ∀w : NormalSphereProduct (handleRadius D₂),‖w.1.val‖≤δ → (T w).val∈O := by
    intro w hw
    exact havoid w.1 (hw.trans (half_le_self hη.le)) w.2
  have hsub : (smallTubeOpen Q T δ:Set (FullLevel U g (cQ-handleHeight Dq)))⊆O := by
    rintro x ⟨z,hz,rfl⟩
    have hp := hprotect (T.symm z) hz.le
    change (T (T.symm z)).val∈(O:Set _) at hp
    rw [T.apply_symm_apply] at hp
    exact hp
  let Oout := openImage (smallTubeOpen Q T δ) O V E
  let Tout := (smallTubeDiffeomorph Q T hδr.le).trans
    (openImageDiffeomorph (smallTubeOpen Q T δ) O V E hsub)
  have hformula (w : NormalSphereProduct δ) : (Tout w).val=
      (E ⟨(T (smallNormalInclusion hδr.le w)).val,hprotect _ w.1.property.le⟩).val := rfl
  refine ⟨hsource,hs,he,hn,hflow,δ,hδ,hδr,hprotect,Oout,Tout,?_,hformula,?_,?_⟩
  · intro u
    rw [hformula]
    have hz : (T (smallNormalInclusion hδr.le (⟨0,by simpa using hδ⟩,u))).val=
        movedBeltAtNext D₂ h₂ Dq hQ B a' u := movedBeltWholeTube_zero D₂ h₂ Dq hQ B a' u
    have hE : (⟨(T (smallNormalInclusion hδr.le (⟨0,by simpa using hδ⟩,u))).val,
        hprotect _ (by simp [smallNormalInclusion];exact hδ.le)⟩ : O)=
        ⟨movedBeltAtNext D₂ h₂ Dq hQ B a' u,hsource u⟩ := Subtype.ext hz
    exact congrArg (fun x : O=>(E x).val) hE
  · intro w
    rw [hformula]
    rfl
  · intro w
    rw [hformula]
    exact canonicalComplementDiffeomorph_ends hρ hρr Φ D₀
      (bandInteriorRegular R _ hQ) (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ)
      upI upB upT ⟨(T (smallNormalInclusion hδr.le w)).val,hprotect _ w.1.property.le⟩


variable {a₀ b₀ : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Produce the actual whole outgoing tube from the prior actual framing producer ONCE. -/
theorem exists_actual_moved_belt_critical_tube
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
                  CanonicalMovedBeltFullTube D₀ D₂ h₂ Dq hQ B a' hρ hρr Φ upI upB upT := by
  obtain ⟨a',ha',har,ρ,hρ,hρr,F,Φ,upI,upB,upT,hframe⟩ :=
    exists_actual_moved_belt_critical_framing D₀ D₂ h₂ B J q hkq hQ hOnly hB hT hε
  exact ⟨a',ha',har,ρ,hρ,hρr,F,Φ,upI,upB,upT,
    canonicalMovedBeltFullTube_of_framing D₀ D₂ h₂ _ hQ B a' hρ hρr Φ upI upB upT hframe⟩

end Poincare4D.ActualMovedBeltCriticalTube
