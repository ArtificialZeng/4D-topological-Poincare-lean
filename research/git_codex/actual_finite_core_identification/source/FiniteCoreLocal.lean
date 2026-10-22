import WholeFiniteCutCore
import Poincare4D.FiniteKinkCore
import FiniteCoreTarget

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

def finiteLocalComparison
    (Ci : ∀ i : P.representatives, LocalSignedComparison G i a r ha (sign (κ i)) χ) :
    LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign :=
  (IsHomeomorph.sigmaMap κ.bijective (fun i => (Ci i).equiv.isHomeomorph)).homeomorph

theorem finiteLocalComparison_port
    (Ci : ∀ i : P.representatives, LocalSignedComparison G i a r ha (sign (κ i)) χ)
    (hA : χ '' closedBall (0:ℂ) a=closedBall 0 GlobalSelfPlumbing.portRadius)
    (hB : χ '' closedBall (0:ℂ) (r/2)=closedBall 0 GlobalSelfPlumbing.normalRadius)
    (i : P.representatives) (side : Bool) (u : sphere (0:ℂ) a)
    (w : closedBall (0:ℂ) (r/2)) :
    finiteLocalComparison Ci (localPort G ha ⟨(i,side),(u,w)⟩)=
    FiniteKinkPlumbing.localPorts sign
      ⟨(κ i,side),(sphereTransport χ a _ hA u,setTransport χ _ _ hB w)⟩ := by
  have hs : (Ci i).sphere u = sphereTransport χ a _ hA u :=
    Subtype.ext ((Ci i).sphere_apply u)
  have hd : (Ci i).disk w = setTransport χ _ _ hB w :=
    Subtype.ext ((Ci i).disk_apply w)
  change (⟨κ i,(Ci i).equiv
    (Quotient.mk _ (localPortParameter G ha (⟨(i,side),(u,w)⟩ : Trace P a r)))⟩ :
    FiniteKinkPlumbing.LocalPatches sign)=_
  cases side
  · rw [(Ci i).left_port,hs,hd]; rfl
  · rw [(Ci i).right_port,hs,hd]; rfl

/-- Original zero-normal parameters really evaluate to the same d. -/
theorem realized_zero (R : RealizedCut G a r ha) (p : CompactParameters S r)
    (hp : p.val.2=0) : G.H p.val=d p.val.1 := by
  rw [←R.realization_mk p]
  exact R.zero p hp

/-- The actual local comparison retains the ENTIRE zero-normal branch formula. -/
theorem finiteLocalComparison_axis
    (Ci : ∀ i : P.representatives, LocalSignedComparison G i a r ha (sign (κ i)) χ)
    (hr : 0<r) (hχ0 : χ 0=0)
    (i : P.representatives) (side : Bool) (u : closedBall (0:ℂ) a) :
    FiniteKinkPlumbing.localsInclusion sign
      (finiteLocalComparison Ci ⟨i,Quotient.mk _
        (branchParameter G i a r ha side ⟨(u.val,0),
          mem_closedBall_zero_iff.mp u.property,by simpa using (half_pos hr).le⟩)⟩)=
    FiniteKinkPlumbing.localInclusion sign (κ i)
      (GlobalPlumbingCore.localAxis (sign (κ i)) side
        ⟨χ u.val,by
          let q : Tube a r := ⟨(u.val,0),mem_closedBall_zero_iff.mp u.property,
            by simpa using (half_pos hr).le⟩
          have hb := ((Ci i).tube q).property.1
          rw [(Ci i).tube_apply q] at hb
          exact mem_closedBall_zero_iff.mpr hb⟩) := by
  let z : Tube a r := ⟨(u.val,0),mem_closedBall_zero_iff.mp u.property,
    by simpa using (half_pos hr).le⟩
  have ht : (Ci i).tube z = ⟨(χ u.val,0),by
      have hb := ((Ci i).tube z).property.1
      rw [(Ci i).tube_apply z] at hb
      exact hb,by norm_num⟩ := by
    apply Subtype.ext
    simpa only [z,hχ0] using (Ci i).tube_apply z
  change FiniteKinkPlumbing.localInclusion sign (κ i)
    ((Ci i).equiv (Quotient.mk _ (branchParameter G i a r ha side z)))=_
  cases side
  · rw [(Ci i).left_eq,ht]; rfl
  · rw [(Ci i).right_eq,ht]; rfl

end Poincare4D.ActualFiniteCoreIdentification
