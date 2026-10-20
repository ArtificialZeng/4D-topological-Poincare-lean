import NormalDirectionChainRule

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMovedBeltTubeFrameCoherence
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
open ActualMovedBeltCriticalTube OpenSubsetNormalFrames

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

/-- The original normal-frame vectors remain exactly the derivative normal
vectors after SAME prior-band map and SAME actual ambient belt move. -/
theorem movedBeltWholeTube_frame_coherence (a' : NormalBall (handleRadius D₂)) :
    let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
    let _ := actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ hQ)
      (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ)
    NormalDerivativeCoherence (beltNormalRadius_pos D₂)
      (fun w=>(movedBeltWholeTube D₂ h₂ Dq hQ B a' w).val)
      (movedBeltAtNext D₂ h₂ Dq hQ B a') (movedBeltAtNext_frame D₂ h₂ Dq hQ B a') := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
  let _ := actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ h₂)
    (bandBottomRegular R _ h₂) (bandTopRegular R _ h₂)
  let _ := actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ hQ)
    (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ)
  let f₀ : NormalSphereProduct (handleRadius D₂)→BeltLevel D₂ := fun w=>beltTubeMap D₂ w
  let e₀ : CellBoundary 3→BeltLevel D₂ := fun u=>beltSphereAt D₂ u
  have hf₀ := actual_indexTwo_beltTube_smooth U g hg D₂
    (bandInteriorRegular R _ h₂) (bandBottomRegular R _ h₂) (bandTopRegular R _ h₂)
  have he₀ := actual_indexTwo_beltSphere_smooth U g hg D₂
    (bandInteriorRegular R _ h₂) (bandBottomRegular R _ h₂) (bandTopRegular R _ h₂)
  have hz₀ : ∀u,f₀ (zeroNormal (beltNormalRadius_pos D₂) u)=e₀ u := beltTube_zero_section D₂
  have hc₀ : NormalDerivativeCoherence (beltNormalRadius_pos D₂) f₀ e₀ (bandBeltSourceFrame D₂ h₂) := by
    intro u i
    change actualBeltNormalVector U g hg D₂ (bandInteriorRegular R _ h₂)
      (bandBottomRegular R _ h₂) (bandTopRegular R _ h₂) u i=_
    rw [actualBeltNormalVector_eq_derivative]
    simp only [equalSphereNormalVector,eq_rec_constant]
    rfl
  let F := B.maps _ h₂ _ hQ
  have hcB := diffeomorph_frame_coherence (beltNormalRadius_pos D₂) f₀ hf₀ e₀ he₀ hz₀
    (bandBeltSourceFrame D₂ h₂) hc₀ F
  have hzB : ∀u,(F∘f₀) (zeroNormal (beltNormalRadius_pos D₂) u)=bandBeltSphere D₂ h₂ B _ hQ u :=
    fun u=>congrArg F (hz₀ u)
  let A := actualBandAmbientBeltDiffeomorph D₂ h₂ B _ hQ a' 1
  have hcA := diffeomorph_frame_coherence (beltNormalRadius_pos D₂) (F∘f₀) (F.contMDiff.comp hf₀)
    (bandBeltSphere D₂ h₂ B _ hQ) (bandBeltSphere_smooth D₂ h₂ B _ hQ) hzB
    (bandBeltFrame D₂ h₂ B _ hQ) hcB A
  have hwhole : (fun w=>(movedBeltWholeTube D₂ h₂ Dq hQ B a' w).val)=A∘(F∘f₀) := by
    funext w
    change A ((bandBeltTube D₂ h₂ B _ hQ) w).val=_
    rw [bandBeltTube_apply_val]
    rfl
  rw [hwhole]
  exact hcA

/-- SAME actual Tout, not a reselected tube: its full formula determines the
two normal derivatives to be exactly the concrete retained transport frame. -/
theorem canonical_tube_frame_coherence (a' : NormalBall (handleRadius D₂))
    {ρ : ℝ} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
    (Φ : ActualRadialExteriorFlow F)
    (upI : ∀w : FullLevel U g (cQ+handleHeight Dq/2),nativeModel.IsInteriorPoint w.val→
      ¬IsCriticalPointAt nativeModel g w.val)
    (upB : ∀x:P,g (bottom (U:Set P) x)=cQ+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:P=>g (bottom (U:Set P) z)) x)
    (upT : ∀x:U,g (top (U:Set P) x)=cQ+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:U=>g (top (U:Set P) z)) x) :
    let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
    let _ := actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ hQ)
      (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ)
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
    let _ := actualFullLevel_isManifold U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
    let T := movedBeltWholeTube D₂ h₂ Dq hQ B a'
    let O := levelComplementOpen Dq hρ hρr (cQ-handleHeight Dq)
    let V := levelComplementOpen Dq hρ hρr (cQ+handleHeight Dq/2)
    let E := canonicalComplementDiffeomorph hρ hρr Φ D₀
      (bandInteriorRegular R _ hQ) (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ) upI upB upT
    ∀(hsource : ∀u,movedBeltAtNext D₂ h₂ Dq hQ B a' u∈O)
      {δ : ℝ} (hδ : 0<δ) (hδr : δ<handleRadius D₂)
      (hprotect : ∀w : NormalSphereProduct (handleRadius D₂),‖w.1.val‖≤δ → (T w).val∈O)
      (Oout : Opens (FullLevel U g (cQ+handleHeight Dq/2)))
      (Tout : NormalSphereProduct δ ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Oout)
      (_hformula : ∀w,(Tout w).val=(E ⟨(T (smallNormalInclusion hδr.le w)).val,
        hprotect _ w.1.property.le⟩).val),
      let e : CellBoundary 3→FullLevel U g (cQ+handleHeight Dq/2) :=
        fun u=>(E ⟨movedBeltAtNext D₂ h₂ Dq hQ B a' u,hsource u⟩).val
      let u₀ : CellBoundary 3 := ⟨EuclideanSpace.single 0 1,by simp⟩
      let o : O := ⟨movedBeltAtNext D₂ h₂ Dq hQ B a' u₀,hsource u₀⟩
      let C := transportFrameBetweenOpens O V o (E o) E
        (movedBeltAtNext D₂ h₂ Dq hQ B a') (movedBeltAtNext_smooth D₂ h₂ Dq hQ B a')
        hsource (movedBeltAtNext_frame D₂ h₂ Dq hQ B a')
      NormalDerivativeCoherence hδ (fun w=>(Tout w).val) e C := by
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
  let _ := actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ hQ)
    (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ)
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  let _ := actualFullLevel_isManifold U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  let T := movedBeltWholeTube D₂ h₂ Dq hQ B a'
  let O := levelComplementOpen Dq hρ hρr (cQ-handleHeight Dq)
  let V := levelComplementOpen Dq hρ hρr (cQ+handleHeight Dq/2)
  let E := canonicalComplementDiffeomorph hρ hρr Φ D₀
    (bandInteriorRegular R _ hQ) (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ) upI upB upT
  dsimp only
  intro hsource δ hδ hδr hprotect Oout Tout hformula
  let Q := movedBeltWholeTubeOpen D₂ h₂ Dq hQ B a'
  let f : NormalSphereProduct δ→FullLevel U g (cQ-handleHeight Dq) :=
    (fun w=>(T w).val)∘smallNormalInclusion hδr.le
  have hf : ContMDiff NormalProductModel (𝓡∂ 4) ∞ f :=
    (wholeTube_smooth Q T).comp (smallNormalInclusion_smooth hδr.le)
  have hz : ∀u,f (zeroNormal hδ u)=movedBeltAtNext D₂ h₂ Dq hQ B a' u :=
    movedBeltWholeTube_zero D₂ h₂ Dq hQ B a'
  have hc := restrict_radius_coherence (beltNormalRadius_pos D₂) hδ hδr.le
    (fun w=>(T w).val) (wholeTube_smooth Q T) (movedBeltAtNext D₂ h₂ Dq hQ B a')
    (movedBeltAtNext_frame D₂ h₂ Dq hQ B a') (movedBeltWholeTube_frame_coherence D₂ h₂ Dq hQ B a')
  let u₀ : CellBoundary 3 := ⟨EuclideanSpace.single 0 1,by simp⟩
  let o : O := ⟨movedBeltAtNext D₂ h₂ Dq hQ B a' u₀,hsource u₀⟩
  have hcE := between_opens_frame_coherence hδ f hf (movedBeltAtNext D₂ h₂ Dq hQ B a')
    (movedBeltAtNext_smooth D₂ h₂ Dq hQ B a') hz (movedBeltAtNext_frame D₂ h₂ Dq hQ B a') hc
    O V o (E o) E hsource (fun w=>hprotect _ w.1.property.le)
  have hmap : (fun w=>(Tout w).val)=(fun w=>(E ⟨f w,hprotect _ w.1.property.le⟩).val) :=
    funext hformula
  rw [hmap]
  exact hcE

/-- Full frozen51 geometry retained witness-for-witness, plus the exact
concrete outgoing frame's normal derivative and quotient-basis equalities. -/
def CanonicalMovedBeltCoherentTube (a' : NormalBall (handleRadius D₂))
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
    let u₀ : CellBoundary 3 := ⟨EuclideanSpace.single 0 1,by simp⟩
    let o : O := ⟨movedBeltAtNext D₂ h₂ Dq hQ B a' u₀,hsource u₀⟩
    let C := transportFrameBetweenOpens O
      (levelComplementOpen Dq hρ hρr (cQ+handleHeight Dq/2)) o (E o) E
      (movedBeltAtNext D₂ h₂ Dq hQ B a') (movedBeltAtNext_smooth D₂ h₂ Dq hQ B a')
      hsource (movedBeltAtNext_frame D₂ h₂ Dq hQ B a')
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e ∧ IsClosedEmbedding e ∧
      Nonempty (ContinuousNormalFrame e) ∧
      (∀u,(e u).val=Φ.flow (movedBeltAtNext D₂ h₂ Dq hQ B a' u).val
        ((cQ+handleHeight Dq/2)-(cQ-handleHeight Dq))) ∧
      ∃δ : ℝ,∃hδ : 0<δ,∃hδr : δ<handleRadius D₂,
        ∃hprotect : ∀w : NormalSphereProduct (handleRadius D₂),‖w.1.val‖≤δ → (T w).val∈O,
          ∃Oout : Opens (FullLevel U g (cQ+handleHeight Dq/2)),
            ∃Tout : NormalSphereProduct δ ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Oout,
              ∃hz : ∀u,(Tout (⟨0,by simpa using hδ⟩,u)).val=e u,
              (∀w,(Tout w).val=
                (E ⟨(T (smallNormalInclusion hδr.le w)).val,
                  hprotect _ w.1.property.le⟩).val) ∧
              (∀w,(Tout w).val.val=Φ.flow
                (T (smallNormalInclusion hδr.le w)).val.val
                ((cQ+handleHeight Dq/2)-(cQ-handleHeight Dq))) ∧
              (∀w,((Tout w).val.val∈range (bottom (U:Set P)) ↔
                (T (smallNormalInclusion hδr.le w)).val.val∈range (bottom (U:Set P))) ∧
                ((Tout w).val.val∈range (top (U:Set P)) ↔
                (T (smallNormalInclusion hδr.le w)).val.val∈range (top (U:Set P)))) ∧
              NormalDerivativeCoherence hδ (fun w=>(Tout w).val) e C ∧
              (∀u i,C.basis u i=Submodule.Quotient.mk
                (mfderiv NormalProductModel (𝓡∂ 4) (fun w=>(Tout w).val) (zeroNormal hδ u)
                  ((EuclideanSpace.basisFun (Fin 2) ℝ) i,0))) ∧
              ∀u,equalSphereNormalBasis (funext hz) u (tubeNormalBasis hδ Oout Tout u)=C.basis u

theorem canonicalMovedBeltCoherentTube_of_full (a' : NormalBall (handleRadius D₂))
    {ρ : ℝ} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
    {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
    (Φ : ActualRadialExteriorFlow F)
    (upI : ∀w : FullLevel U g (cQ+handleHeight Dq/2),nativeModel.IsInteriorPoint w.val→
      ¬IsCriticalPointAt nativeModel g w.val)
    (upB : ∀x:P,g (bottom (U:Set P) x)=cQ+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:P=>g (bottom (U:Set P) z)) x)
    (upT : ∀x:U,g (top (U:Set P) x)=cQ+handleHeight Dq/2→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:U=>g (top (U:Set P) z)) x)
    (hfull : CanonicalMovedBeltFullTube D₀ D₂ h₂ Dq hQ B a' hρ hρr Φ upI upB upT) :
    CanonicalMovedBeltCoherentTube D₀ D₂ h₂ Dq hQ B a' hρ hρr Φ upI upB upT := by
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hQ
  let _ := actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ hQ)
    (bandBottomRegular R _ hQ) (bandTopRegular R _ hQ)
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  let _ := actualFullLevel_isManifold U g D₀.smooth (cQ+handleHeight Dq/2) upI upB upT
  obtain ⟨hsource,hs,he,hn,hflow,δ,hδ,hδr,hprotect,Oout,Tout,hzero,hformula,hwholeflow,hends⟩ := hfull
  have hc := canonical_tube_frame_coherence D₀ D₂ h₂ Dq hQ B a' hρ hρr Φ upI upB upT
    hsource hδ hδr hprotect Oout Tout hformula
  refine ⟨hsource,hs,he,hn,hflow,δ,hδ,hδr,hprotect,Oout,Tout,hzero,hformula,hwholeflow,hends,hc,?_,?_⟩
  · intro u i
    rw [←hc u i]
    exact ContinuousNormalFrame.basis_eq _ u i
  · intro u
    exact coherent_tube_basis_eq hδ Oout Tout _ (funext hzero) _ hc u

variable {a₀ b₀ : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Consume the actual full-tube producer ONCE; retain all its original
choices and append exact concrete frame coherence. -/
theorem exists_actual_moved_belt_coherent_tube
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
                  CanonicalMovedBeltCoherentTube D₀ D₂ h₂ Dq hQ B a' hρ hρr Φ upI upB upT := by
  obtain ⟨a',ha',har,ρ,hρ,hρr,F,Φ,upI,upB,upT,hfull⟩ :=
    exists_actual_moved_belt_critical_tube D₀ D₂ h₂ B J q hkq hQ hOnly hB hT hε
  exact ⟨a',ha',har,ρ,hρ,hρr,F,Φ,upI,upB,upT,
    canonicalMovedBeltCoherentTube_of_full D₀ D₂ h₂ _ hQ B a' hρ hρr Φ upI upB upT hfull⟩

end Poincare4D.ActualMovedBeltTubeFrameCoherence
