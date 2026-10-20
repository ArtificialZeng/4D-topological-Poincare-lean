import NativeStageDeepSquare

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualFiniteHighSlabPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open NativeComparisonTransport CountableMorseSupplier ActualNativeHighHandlePi1
open HCAllStrataCriticalValueContract ControlledAllStrataAttachment ActualNativeStageInclusionPi1

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- Actual original singleton native crossing: the comparison and rounding
are internally PRODUCED, all original physical cells proved absent, and the
result is the pi1 map of the LITERAL lower-to-UPPER inclusion at ANY basepoint.
Connectivity of this actual lower remains a genuine explicit premise. -/
theorem exists_actual_native_stage_connected_inclusion_pi1
    (D : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (p : {x:CappedCylinder (U:Set P)|g x∈Icc u v ∧ IsCriticalPointAt nativeModel g x})
    (hpopen : g p.val∈Ioo u v)
    (honly : ∀x,g x∈Icc u v→IsCriticalPointAt nativeModel g x→x=p.val)
    (hBreg : ∀x:P,f₀ x∈Icc u v→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x:U,f₁ x∈Icc u v→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (hk : 3≤F.interior.k p) (η : ℝ) (hη : 0<η) :
    ∃ρ:ℝ,0<ρ ∧ ρ≤η ∧ ∃A:JointRoundings F (g p.val) ρ,
      ∀hPC:PathConnectedSpace A.cut.lowerSet,
        letI:=hPC
        PathConnectedSpace (SublevelSpace g (g p.val+A.b/4)) ∧
        ∀x:A.cut.lowerSet,Bijective (FundamentalGroup.map (actualStageInclusion A) x) := by
  let c:=g p.val
  have huv : u<v:=hpopen.1.trans hpopen.2
  have hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro x hx hcx
      have hband : g x∈Icc u v:=by rw [hx];exact ⟨le_rfl,huv.le⟩
      have heq:=honly x hband hcx
      have hvalue : g p.val=u:=by simpa only [heq] using hx
      linarith [hpopen.1]
    · intro x hx hcx
      have hband : g x∈Icc u v:=by rw [hx];exact ⟨huv.le,le_rfl⟩
      have heq:=honly x hband hcx
      have hvalue : g p.val=v:=by simpa only [heq] using hx
      linarith [hpopen.2]
    · intro x hx
      exact hBreg x (by rw [hx];exact ⟨le_rfl,huv.le⟩)
    · intro x hx
      exact hBreg x (by rw [hx];exact ⟨huv.le,le_rfl⟩)
    · intro x hx
      exact hTreg x (by rw [hx];exact ⟨le_rfl,huv.le⟩)
    · intro x hx
      exact hTreg x (by rw [hx];exact ⟨huv.le,le_rfl⟩)
  let ε:ℝ:=min η (min (c-u) (v-c)/2)
  have hε:0<ε:=lt_min hη (half_pos (lt_min (sub_pos.mpr hpopen.1) (sub_pos.mpr hpopen.2)))
  have hεη:ε≤η:=min_le_left _ _
  have hεu:ε≤(c-u)/2:= (min_le_right _ _).trans (by gcongr;exact min_le_left _ _)
  have hc : c∈allCriticalValues F := by
    apply (exact_membership_checkpoint F c).mpr
    exact Or.inl ⟨p.val,p.property.1,p.property.2,rfl⟩
  obtain ⟨ρ,hρ,hρε,A,_E,e,_hevalue,hefix,_⟩:=
    exists_actual_relative_all_cell_attachment F hends c hc ε hε
      D.smooth D.sublevels
      (congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D))
      (congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq D))
  let q : InteriorAt (g:=g) (u:=u) (v:=v) c:=⟨p,rfl⟩
  have hset:=original_all_cell_union_eq_native A.cut q honly hBreg hTreg
  let eN : nativeCellUnion A.cut q≃ₜSublevelSpace g (c+A.b/4):=
    (Homeomorph.setCongr hset).symm.trans e
  have hfixN (z:nativeCellUnion A.cut q) (hz:g z.val≤c-A.b) : (eN z).val=z.val :=
    hefix ((Homeomorph.setCongr hset).symm z) hz
  have hdeepu:u<c-A.b:=by
    have hb:=A.small
    have hcu:0<c-u:=sub_pos.mpr hpopen.1
    linarith
  have hupperv:c-A.cut.δ<v:=by
    rw [A.cut_eq]
    have hcv:c<v:=hpopen.2
    linarith [A.positive]
  have hbuffer (t:ℝ) (ht:t∈Icc (c-A.b) (c-A.cut.δ)) : t∈Icc u v:=
    ⟨hdeepu.le.trans ht.1,ht.2.trans hupperv.le⟩
  have hreg (x) (hx:g x∈Icc (c-A.b) (c-A.cut.δ)) :
      ¬IsCriticalPointAt nativeModel g x := by
    intro hcx
    have heq:=honly x (hbuffer _ hx) hcx
    have hval:g x=c:=by rw [heq]
    rw [hval] at hx
    have hδ:=A.cut.δ_pos
    linarith [hx.2]
  refine ⟨ρ,hρ,hρε.trans hεη,A,?_⟩
  intro hPC
  let :=hPC
  constructor
  · let φ:=nativeAttaching A.cut q
    let _ : PathConnectedSpace (Handle.AdjunctionSpace (F.interior.k p) (5-F.interior.k p) φ):=
      ThickHighHandlePi1.pathConnected_handleAdjunction (F.interior.k p) (5-F.interior.k p)
        hk φ (continuous_nativeAttaching A.cut q)
    exact ((nativeHandleUnionHomeomorph A.cut q D.smooth.continuous).trans eN).pathConnectedSpace
  · intro x
    exact stage_inclusion_pi1_of_actual_deep_comparison D A q hk hreg
      (fun x hx=>hBreg x (hbuffer _ hx)) (fun x hx=>hTreg x (hbuffer _ hx)) eN hfixN x

end Poincare4D.ActualFiniteHighSlabPi1
