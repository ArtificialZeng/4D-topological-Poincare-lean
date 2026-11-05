import OriginalGroupLabelFamilyAdapterLiteral
import OriginalZeroWhiskerMain
import TrackedWhisker
import ResidualGroupClause

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.ActualOriginalResidualGroupLabels
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalSameCapBoundaryFrame (disk)
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualExpandedSphereResidualLedger ActualOriginalExpandedSphereLedgerApplication
open ActualMaskedCapSphereFeet (selectedSphere negParameter)
open ActualOriginalCommonUnitLedger (selectedCommonUnitProperty protectedCommonUnitSphereFamilyProperty)
open ActualPhaseLiftCompression (twoLiftCompressionMap)
open ActualRoundedCompressionProfiles (phaseClock radialProfile)
open WhiskeredWhitney

private theorem reindex_retained_label {A B X : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    {S T : C(A,X)} (f : C(B,X)) (qUnit : A) (y0 : B)
    (hST : S=T) {a a' : A} {b b' : B} (ha : a'=a) (hb : b'=b)
    (hu : S qUnit=f y0) (hu' : T qUnit=f y0)
    (h : S a=f b) (h' : T a'=f b') (p : Path qUnit a) (q : Path y0 b) :
    whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu) h p q =
      whiskeredIntersectionLabel (retainedUnitWhiskers T f qUnit y0 hu') h'
        (p.cast rfl ha) (q.cast rfl hb) := by
  subst T
  subst a'
  subst b'
  simp only [Path.cast_rfl_rfl]

private theorem selectedGroupLabel_of_common {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R κ : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {χ : ℂ → ℝ}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : Circle} {δ a b etaOld : ℝ}
    {e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    {mu : cutIndex cap g r → ℤ}
    (hR : 0<R) (hg : Continuous g) (hZero : centralResidualLabelProperty cap c)
    (hκ : 0<κ) (hκR : κ<TorusNeighborhood.collarWidth/2) (hκ4 : κ<1/4)
    (hδ : 0<δ) (hδπ : δ<Real.pi/4)
    (hCollar : ∀ z : ℂ, |‖z‖-1|<κ → cap z=c (z,(β:ℂ)))
    (hEtaOld : 0<etaOld)
    (hE0 : ∀ j, (e ⟨0,mem_ball_self hEtaOld⟩ j).val=j.val)
    (hECont : Continuous (fun p : ball (0:ℂ) etaOld × cutIndex cap g r => (e p.1 p.2).val))
    (finiteJ : Fintype (cutIndex cap g r))
    (hFixed : fixedSelectedSphereProperty cap P G χ c κ β δ etaOld a b)
    (hOld : selectedCommonUnitProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu) :
    selectedGroupLabelProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu := by
  classical
  let : SimplyConnectedSpace (CellBoundary 3) := cellBoundaryThree_simplyConnected
  let : ContractibleSpace (closedBall (0:ℂ) R) :=
    (convex_closedBall (0:ℂ) R).contractibleSpace ⟨0,mem_closedBall_self hR.le⟩
  let : Fintype (cutIndex cap g r) := finiteJ
  obtain ⟨hProf,_hClockL,_hClockU,hSJoint,hSZero,_hSlice⟩ := hFixed
  obtain ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,hCommon⟩ := hOld
  refine ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,finiteJ,?_⟩
  let S := fun z : ℂ => selectedSphere c G χ κ β δ a b z
  let f : C(closedBall (0:ℂ) R,X) :=
    ⟨fun y => g y.val,hg.comp continuous_subtype_val⟩
  let oldv : ball (0:ℂ) eta → ball (0:ℂ) etaOld :=
    fun u => ⟨u.val,ball_subset_ball hLt.le u.property⟩
  let inc : ball (0:ℂ) etaSign → ball (0:ℂ) eta :=
    fun v => ⟨v.val,ball_subset_ball hSign.le v.property⟩
  have hOldCont : Continuous oldv :=
    continuous_subtype_val.subtype_mk (fun u => (oldv u).property)
  have hIncCont : Continuous inc :=
    continuous_subtype_val.subtype_mk (fun v => (inc v).property)
  have hNegCont : Continuous (negParameter : ball (0:ℂ) etaOld → ball (0:ℂ) etaOld) :=
    continuous_subtype_val.neg.subtype_mk (fun u => (negParameter u).property)
  have hSlice (u : ball (0:ℂ) eta) : Continuous (S u.val) := by
    exact hSJoint.comp
      (show Continuous (fun p : CellBoundary 3 => (oldv u,p)) from continuous_const.prodMk continuous_id)
  let sMap (u : ball (0:ℂ) eta) : C(CellBoundary 3,X) := ⟨S u.val,hSlice u⟩
  have hHit (u : ball (0:ℂ) eta) : sMap u qUnit=f y0 := by
    have h := (E u none).property
    change S u.val (E u none).val.1=g ((E u none).val.2:ℂ) at h
    change S u.val qUnit=g (y0:ℂ)
    simpa only [hNone u] using h
  let W (u : ball (0:ℂ) eta) := retainedUnitWhiskers (sMap u) f qUnit y0 (hHit u)
  let l (j : cutIndex cap g r) : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) := some (Sum.inl j)
  let u (j : cutIndex cap g r) : Option (Sum (cutIndex cap g r) (cutIndex cap g r)) := some (Sum.inr j)
  let v0 : ball (0:ℂ) etaSign := ⟨0,mem_ball_self hEtaSign⟩
  let i0 := inc v0
  have hOld0 : oldv i0=⟨0,mem_ball_self hEtaOld⟩ := Subtype.ext rfl
  have hNeg0 : negParameter (oldv i0)=oldv i0 := Subtype.ext (by change -(0:ℂ)=0; simp)
  have hS0 (p : CellBoundary 3) :
      sMap i0 p=twoLiftCompressionMap c cap κ β (phaseClock δ b) (radialProfile a b) p :=
    congrFun hSZero p

  have hZeroLabels (j : cutIndex cap g r)
      (pL : Path qUnit (E i0 (l j)).val.1) (pU : Path qUnit (E i0 (u j)).val.1)
      (qL0 : Path y0 (E i0 (l j)).val.2) (qU0 : Path y0 (E i0 (u j)).val.2) :
      whiskeredIntersectionLabel (W i0) (E i0 (l j)).property pL qL0 =
        whiskeredIntersectionLabel (W i0) (E i0 (u j)).property pU qU0 := by
    obtain ⟨hL,hU,hEL,hEL2,hEU,hEU2,hDeepL,_hDeepU,_hRankL,_hRankU⟩ := hFeet i0 j
    have hE0j : (e (oldv i0) j).val=j.val := by
      rw [hOld0]
      exact hE0 j
    let x : ActualCapCoordHemisphereIdentification.disk := ⟨j.val.1,j.property.1⟩
    have hxEq :
        (⟨(e (oldv i0) j).val.1,(e (oldv i0) j).property.1⟩ :
          ActualCapCoordHemisphereIdentification.disk)=x :=
      Subtype.ext (congrArg Prod.fst hE0j)
    have hENeg : (e (negParameter (oldv i0)) j).val=j.val := by
      rw [hNeg0]
      exact hE0j
    have hxNegEq :
        (⟨(e (negParameter (oldv i0)) j).val.1,(e (negParameter (oldv i0)) j).property.1⟩ :
          ActualCapCoordHemisphereIdentification.disk)=x :=
      Subtype.ext (congrArg Prod.fst hENeg)
    have hLower : qL i0 j=(ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm x).val :=
      hL.trans (congrArg (fun z : ActualCapCoordHemisphereIdentification.disk =>
        (ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm z).val) hxEq)
    have hUpper : qU i0 j=(ActualCapCoordHemisphereIdentification.upperHomeomorph.symm x).val :=
      hU.trans (congrArg (fun z : ActualCapCoordHemisphereIdentification.disk =>
        (ActualCapCoordHemisphereIdentification.upperHomeomorph.symm z).val) hxNegEq)
    have hx : ‖x.val‖≤1-κ/2 := by
      have hd : ‖CompressionSphere.capCoord (qL i0 j)‖≤1-κ/2 := hDeepL.2
      rw [hLower,ActualCapCoordHemisphereIdentification.lowerHomeomorph_inverse_coordinate] at hd
      exact hd
    let y := (E i0 (l j)).val.2
    have hyL : (y:ℂ)=j.val.2 := hEL2.trans (congrArg Prod.snd hE0j)
    have hyU : ((E i0 (u j)).val.2:ℂ)=j.val.2 := hEU2.trans (congrArg Prod.snd hENeg)
    have hyEq : (E i0 (u j)).val.2=y := Subtype.ext (hyU.trans hyL.symm)
    have hxy : cap x.val=f y := by
      change cap j.val.1=g y.val
      rw [hyL]
      exact j.property.2.2
    obtain ⟨hZL,hZU,hZeroEq⟩ := hZero β κ δ a b hκ hκR hκ4 hδ hδπ hProf hCollar
      (sMap i0) hS0 x hx R hR f y hxy
    have hpL := (hEL.trans hLower).symm
    have hpU := (hEU.trans hUpper).symm
    have hReL := reindex_retained_label f qUnit y0 rfl hpL rfl (hHit i0) (hHit i0)
      (E i0 (l j)).property hZL pL qL0
    have hReU := reindex_retained_label f qUnit y0 rfl hpU hyEq.symm (hHit i0) (hHit i0)
      (E i0 (u j)).property hZU pU qU0
    rw [Path.cast_rfl_rfl] at hReL
    have hSameRight := whiskered_label_source_choice (W i0) hZU
      (pU.cast rfl hpU) (pU.cast rfl hpU) qL0 (qU0.cast rfl hyEq.symm)
    exact hReL.trans ((hZeroEq (W i0) (pL.cast rfl hpL) (pU.cast rfl hpU) qL0).trans
      (hSameRight.trans hReU.symm))

  intro v
  obtain ⟨hUnitHit,hNative,hSignCoeff⟩ := hCommon v
  let vi := inc v
  refine ⟨hUnitHit,hNative,hSignCoeff,hSlice vi,f.continuous,?_⟩
  let tau : I → ball (0:ℂ) etaSign := fun t => ⟨(t:ℝ) • v.val,by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt
      (mem_ball_zero_iff.mp v.property)⟩
  have hTauCont : Continuous tau :=
    (continuous_subtype_val.smul continuous_const).subtype_mk (fun t => (tau t).property)
  have hTau0 : tau 0=v0 := Subtype.ext (by simp [tau,v0])
  have hTau1 : tau 1=v := Subtype.ext (by simp [tau])
  have hTInc : Continuous (fun t : I => inc (tau t)) := hIncCont.comp hTauCont
  have hTOld : Continuous (fun t : I => oldv (inc (tau t))) := hOldCont.comp hTInc
  let F : C(I × CellBoundary 3,X) :=
    ⟨fun p => S (inc (tau p.1)).val p.2,
      hSJoint.comp ((hTOld.comp continuous_fst).prodMk continuous_snd)⟩
  have hBase (t : I) : F (t,qUnit)=f y0 := hHit (inc (tau t))
  have hMap0 : sMap i0=trackedWhiskerSlice F 0 := by
    apply ContinuousMap.ext
    intro p
    change S i0.val p=S (inc (tau 0)).val p
    rw [hTau0]
  have hMap1 : sMap vi=trackedWhiskerSlice F 1 := by
    apply ContinuousMap.ext
    intro p
    change S vi.val p=S (inc (tau 1)).val p
    rw [hTau1]
  have hTransport (k : Option (Sum (cutIndex cap g r) (cutIndex cap g r)))
      (ha : Continuous (fun t : I => (E (inc (tau t)) k).val.1))
      (hb : Continuous (fun t : I => (E (inc (tau t)) k).val.2))
      (p0 : Path qUnit (E i0 k).val.1) (p1 : Path qUnit (E vi k).val.1)
      (q0 : Path y0 (E i0 k).val.2) (q1 : Path y0 (E vi k).val.2) :
      whiskeredIntersectionLabel (W i0) (E i0 k).property p0 q0 =
        whiskeredIntersectionLabel (W vi) (E vi k).property p1 q1 := by
    let aTrack : C(I,CellBoundary 3) := ⟨fun t => (E (inc (tau t)) k).val.1,ha⟩
    let bTrack : C(I,closedBall (0:ℂ) R) := ⟨fun t => (E (inc (tau t)) k).val.2,hb⟩
    have hTrack (t : I) : F (t,aTrack t)=f (bTrack t) := (E (inc (tau t)) k).property
    have ha0 : aTrack 0=(E i0 k).val.1 := congrArg (fun z => (E (inc z) k).val.1) hTau0
    have ha1 : aTrack 1=(E vi k).val.1 := congrArg (fun z => (E (inc z) k).val.1) hTau1
    have hb0 : bTrack 0=(E i0 k).val.2 := congrArg (fun z => (E (inc z) k).val.2) hTau0
    have hb1 : bTrack 1=(E vi k).val.2 := congrArg (fun z => (E (inc z) k).val.2) hTau1
    have hStart := reindex_retained_label f qUnit y0 hMap0 ha0 hb0 (hHit i0) (hBase 0)
      (E i0 k).property (hTrack 0) p0 q0
    have hEnd := reindex_retained_label f qUnit y0 hMap1 ha1 hb1 (hHit vi) (hBase 1)
      (E vi k).property (hTrack 1) p1 q1
    have hTr := actual_tracked_whisker (CellBoundary 3) (closedBall (0:ℂ) R) X
      F f qUnit y0 hBase aTrack bTrack hTrack
      (p0.cast rfl ha0) (p1.cast rfl ha1) (q0.cast rfl hb0) (q1.cast rfl hb1)
    exact hStart.trans (hTr.trans hEnd.symm)

  apply actual_residual_group_clause (CellBoundary 3) (closedBall (0:ℂ) R) X (cutIndex cap g r)
    (sMap vi) f (E vi) qUnit y0 hUnitHit (hNone vi) mu sigmaUnit
  intro j pL pU qL1 qU1
  have haL : Continuous (fun t : I => (E (inc (tau t)) (l j)).val.1) :=
    (hQL.comp (hTInc.prodMk continuous_const)).congr
      (fun t => ((hFeet (inc (tau t)) j).2.2.1).symm)
  have haU : Continuous (fun t : I => (E (inc (tau t)) (u j)).val.1) :=
    (hQU.comp (hTInc.prodMk continuous_const)).congr
      (fun t => ((hFeet (inc (tau t)) j).2.2.2.2.1).symm)
  have hbLVal : Continuous (fun t : I => ((E (inc (tau t)) (l j)).val.2:ℂ)) :=
    (continuous_snd.comp (hECont.comp (hTOld.prodMk continuous_const))).congr
      (fun t => ((hFeet (inc (tau t)) j).2.2.2.1).symm)
  have hbUVal : Continuous (fun t : I => ((E (inc (tau t)) (u j)).val.2:ℂ)) :=
    (continuous_snd.comp (hECont.comp ((hNegCont.comp hTOld).prodMk continuous_const))).congr
      (fun t => ((hFeet (inc (tau t)) j).2.2.2.2.2.1).symm)
  have hbL : Continuous (fun t : I => (E (inc (tau t)) (l j)).val.2) :=
    hbLVal.subtype_mk (fun t => (E (inc (tau t)) (l j)).val.2.property)
  have hbU : Continuous (fun t : I => (E (inc (tau t)) (u j)).val.2) :=
    hbUVal.subtype_mk (fun t => (E (inc (tau t)) (u j)).val.2.property)
  let pL0 : Path qUnit (E i0 (l j)).val.1 := PathConnectedSpace.somePath _ _
  let pU0 : Path qUnit (E i0 (u j)).val.1 := PathConnectedSpace.somePath _ _
  let qL0 : Path y0 (E i0 (l j)).val.2 := PathConnectedSpace.somePath _ _
  let qU0 : Path y0 (E i0 (u j)).val.2 := PathConnectedSpace.somePath _ _
  exact (hTransport (l j) haL hbL pL0 pL qL0 qL1).symm.trans
    ((hZeroLabels j pL0 pU0 qL0 qU0).trans (hTransport (u j) haU hbU pU0 pU qU0 qU1))

theorem protectedGroupLabelSphereFamily_of_common {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    {r R : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {betaMark : ℂ}
    (hR : 0<R) (hg : Continuous g)
    (hCollar : ∀ z : ℂ, |‖z‖-1|<ao/2 → cap z=c (z,betaMark))
    (hZero : centralResidualLabelProperty cap c)
    (hFamily : protectedCommonUnitSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX) :
    protectedGroupLabelSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX := by
  intro caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,hExpanded⟩ := hFamily caller hcaller
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,?_⟩
  intro β hβ
  obtain ⟨sigma,hsigma,hProfile⟩ := hExpanded β hβ
  refine ⟨sigma,hsigma,?_⟩
  intro κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  obtain ⟨a,b,hFixed,hSelected⟩ := hProfile κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  have hκao := (lt_min_iff.mp hκbounds).1
  have hκR := (lt_min_iff.mp hκbounds).2
  have hLocalCollar (z : ℂ) (hz : |‖z‖-1|<κ) : cap z=c (z,(β:ℂ)) := by
    rw [hβ]
    exact hCollar z (hz.trans hκao)
  exact ⟨a,b,hFixed,selectedGroupLabel_of_common cap g hR hg hZero
    hκ hκR hκsmall hδ hδquarter hLocalCollar heta0 hold.1 hold.2.1
    Q.finite_pairs.fintype hFixed hSelected⟩

theorem actual_original_group_label_family_adapter : originalGroupLabelFamilyAdapterTarget := by
  intro X _ _ _ _ cap g r R P G Q ao U y0 c betaMark oX hR hg hCollar hZero hFamily
  exact protectedGroupLabelSphereFamily_of_common cap g oX hR hg hCollar hZero hFamily

private theorem selectedGroupLabel_forget {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R κ : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P} {χ : ℂ → ℝ}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : Circle} {δ a b etaOld : ℝ}
    {e : ∀ v : ball (0:ℂ) etaOld, cutIndex cap g r ≃
      MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    {mu : cutIndex cap g r → ℤ}
    (h : selectedGroupLabelProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu) :
    selectedCommonUnitProperty cap g P G χ c r R κ β δ a b etaOld e y0 oX mu := by
  obtain ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,_finiteJ,hCommon⟩ := h
  refine ⟨eta,heta,hLt,qUnit,qL,qU,E,hUnit,hOut,hNone,hFeet,hQL,hQU,hFinite,hInj,
    etaSign,hEtaSign,hSign,hResidual,sigmaUnit,hSigma,?_⟩
  intro v
  obtain ⟨hUnitHit,hNative,hSignCoeff,_hLabels⟩ := hCommon v
  exact ⟨hUnitHit,hNative,hSignCoeff⟩

theorem protectedGroupLabelSphereFamily_forget {X : Type}
    [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) {r R : ℝ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {betaMark : ℂ}
    {oX : DifferentialGeometry.ManifoldOrientation JFour X 4}
    (h : protectedGroupLabelSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX) :
    protectedCommonUnitSphereFamilyProperty cap g r R P G Q ao U y0 c betaMark oX := by
  intro caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,hExpanded⟩ := h caller hcaller
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,eta0,heta0,hetabound,
    hjoint,e,mu,hUnits,hold,hSphere,?_⟩
  intro β hβ
  obtain ⟨sigma,hsigma,hProfile⟩ := hExpanded β hβ
  refine ⟨sigma,hsigma,?_⟩
  intro κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  obtain ⟨a,b,hFixed,hSelected⟩ := hProfile κ hκ hκsigma hκbounds hκsmall δ hδ hδquarter
  exact ⟨a,b,hFixed,selectedGroupLabel_forget cap g hSelected⟩

theorem actual_original_group_label_family_adapter_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (r R : ℝ) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P)
    (Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r))
    (aOriginal : ℝ) (U : Set X) (y0 : closedBall (0:ℂ) R)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (betaMark : ℂ)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
    0 < R → Continuous g →
    (∀ z : ℂ, |‖z‖-1|<aOriginal/2 → cap z=c (z,betaMark)) →
    centralResidualLabelProperty cap c →
    protectedCommonUnitSphereFamilyProperty cap g r R P G Q aOriginal U y0 c betaMark oX →
    protectedGroupLabelSphereFamilyProperty cap g r R P G Q aOriginal U y0 c betaMark oX :=
  originalGroupLabelFamilyAdapterTarget_iff_literal.mp actual_original_group_label_family_adapter

#print axioms protectedGroupLabelSphereFamily_of_common
#print axioms protectedGroupLabelSphereFamily_forget
#print axioms actual_original_group_label_family_adapter
#print axioms actual_original_group_label_family_adapter_literal
end Poincare4D.ActualOriginalResidualGroupLabels
