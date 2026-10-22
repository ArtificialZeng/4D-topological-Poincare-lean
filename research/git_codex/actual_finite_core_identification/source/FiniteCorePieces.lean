import WholeFiniteCutCore
import Poincare4D.FiniteKinkCore
import FiniteCoreTarget
import FiniteCoreLocal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteCoreIdentification
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open ActualWholeFiniteCutComparison

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}



variable {G : CompatiblePlumbingData d S P} {a r : ℝ} {ha : CutRadius G a}
  {n : ℕ} {κ : P.representatives ≃ Fin n} {sign : Fin n → Bool} {χ : ℂ ≃ₜ ℂ}

theorem core_outside
    (hr : 0<r) (h : S ≃ₜ FiniteKinkCore.SourceDisk n)
    (B : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n)
    (hBmap : ∀ z, (B z).val=(h z.val).val) (hχ0 : χ 0=0)
    {L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign}
    {O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n}
    (hO : ∀p,(O p).1=B p.1 ∧ (O p).2.val=χ p.2.val)
    (R : RealizedCut G a r ha) (C : WholeFiniteCutComparison G a r ha n sign L O R)
    (z : FiniteKinkCore.outerPiece n) :
    realizedMap R C.equiv (FiniteKinkCore.coreDisk sign z.val)=d (h.symm z.val).val := by
  let b : FiniteKinkPorts.Base n := ⟨z.val.val,z.property⟩
  let p : Outside G a r := (B.symm b,⟨0,by simpa using (half_pos hr).le⟩)
  have hOp : O p=(b,GlobalPlumbingCore.normalZero) := by
    apply Prod.ext
    · rw [(hO p).1]; exact B.apply_symm_apply b
    · apply Subtype.ext
      exact (hO p).2.trans hχ0
  have hbp : p.1.val=h.symm z.val := by
    apply h.injective
    apply Subtype.ext
    have hb := hBmap p.1
    change (B (B.symm b)).val=(h p.1.val).val at hb
    rw [B.apply_symm_apply] at hb
    exact hb.symm.trans (congrArg Subtype.val (h.apply_symm_apply z.val)).symm
  rw [FiniteKinkCore.core_on_outerPiece sign z]
  change realizedMap R C.equiv (FiniteKinkPlumbing.outsideInclusion sign
    (b,GlobalPlumbingCore.normalZero))=_
  rw [←hOp,C.realized_outside p,realized_zero R (outsideParameter G p) rfl]
  change d p.1.val.val=_
  rw [hbp]

theorem core_hole
    (Ci : ∀ i : P.representatives, LocalSignedComparison G i a r ha (sign (κ i)) χ)
    (hr : 0<r) (hχ0 : χ 0=0)
    (hA : χ '' closedBall (0:ℂ) a=closedBall 0 GlobalSelfPlumbing.portRadius)
    {O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n}
    (R : RealizedCut G a r ha)
    (C : WholeFiniteCutComparison G a r ha n sign (finiteLocalComparison Ci) O R)
    (i : P.representatives) (side : Bool)
    (z : FiniteKinkCore.holePiece (κ i,side)) :
    realizedMap R C.equiv (FiniteKinkCore.coreDisk sign z.val)=
      d (center (i,side)+χ.symm (FiniteKinkCore.holeCoordinate (κ i,side) z).val) := by
  let w := FiniteKinkCore.holeCoordinate (κ i,side) z
  let u : closedBall (0:ℂ) a := ⟨χ.symm w.val,by
    apply (mapped_mem_iff χ _ _ hA _).mp
    simpa only [χ.apply_symm_apply] using w.property⟩
  let q : Tube a r := ⟨(u.val,0),mem_closedBall_zero_iff.mp u.property,
    by simpa using (half_pos hr).le⟩
  have he := finiteLocalComparison_axis Ci hr hχ0 i side u
  have he' : FiniteKinkPlumbing.localsInclusion sign
      (finiteLocalComparison Ci ⟨i,Quotient.mk _ (branchParameter G i a r ha side q)⟩)=
      FiniteKinkCore.holeCore sign (κ i,side) z := by
    convert he using 1
    · apply congrArg (FiniteKinkPlumbing.localInclusion sign (κ i))
      apply congrArg (GlobalPlumbingCore.localAxis (sign (κ i)) side)
      apply Subtype.ext
      exact (χ.apply_symm_apply w.val).symm
  rw [FiniteKinkCore.core_on_holePiece sign (κ i,side) z]
  rw [←he',C.realized_local i (branchParameter G i a r ha side q),
    realized_zero R (branchParameter G i a r ha side q).val rfl]
  rfl

end Poincare4D.ActualFiniteCoreIdentification
