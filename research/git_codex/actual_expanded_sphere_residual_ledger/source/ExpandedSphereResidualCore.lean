import ExpandedSphereControls

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualExpandedSphereResidualLedger
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualSameGMixedHitContinuation ActualOriginalFiniteMixedPlumbing
open ActualTwoCapCompressionSphere ActualRoundedCompressionProfiles
open ActualIncomingJointCollar ActualPhaseLiftCompression ActualCompressionCapPairing
open ActualMaskedCapSphereFeet ActualMaskedTwoCapSphere

/-- All true suppliers are consumed on the SAME old family and caller's
fixed profiles. The final equivalence covers the entire spherical source. -/
theorem expandedSphereResidualLedgerTarget_holds : expandedSphereResidualLedgerTarget := by
  intro X _ _ _ _ cap g hc _hrank hg P G r R hr hrR Q hFinite χ hχ hχrange
    ao eta0 hao hao1 heta0 hetaG hsupport e he hmask hphysical hstrict
    c Rchart hRchart hsrc u β y0 hi hcol
  let J := cutIndex cap g r
  have hOmega : tsupport χ⊆G.Omega := fun _ hz=>(hsupport hz).1
  obtain ⟨eta,heta,hetaOld,eR,heR,havoid⟩ := common_masked_parameter_control
    hc hg G χ hχ hχrange hOmega r R eta0 hr hrR heta0 hetaG e he hphysical hstrict y0
  let oldv : ball (0:ℂ) eta → ball (0:ℂ) eta0 :=
    fun v=>⟨v.val,ball_subset_ball hetaOld.le v.property⟩
  let es : ∀ v : ball (0:ℂ) eta,
      J ≃ MixedPairs (maskedParallel G χ v.val) g sourceDisk (closedBall (0:ℂ) r) :=
    fun v=>e (oldv v)
  have hOldv : Continuous oldv := continuous_subtype_val.subtype_mk _
  have hes : Continuous (fun p : ball (0:ℂ) eta × J=>(es p.1 p.2).val) :=
    he.comp ((hOldv.comp continuous_fst).prodMk continuous_snd)
  have hphys : ∀ (v w : ball (0:ℂ) eta) (j k : J),
      maskedParallel G χ v.val (es v j).val.1=maskedParallel G χ w.val (es w k).val.1 →
      j=k ∧ v=w := by
    intro v w j k h
    obtain ⟨hjk,hvw⟩ := hphysical (oldv v) (oldv w) j k h
    have hvval : v.val=w.val := congrArg (fun z : ball (0:ℂ) eta0=>z.val) hvw
    exact ⟨hjk,Subtype.ext hvval⟩
  let _ : CompactSpace (closedBall (0:ℂ) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hfg : Continuous (fun y : closedBall (0:ℂ) R=>g (y:ℂ)) :=
    hg.comp continuous_subtype_val
  obtain ⟨sigma,hsigma,hNoncap⟩ :=
    ActualSelectedTwoCapNoncapLedger.actual_selected_two_cap_noncap_ledger X
      c Rchart hRchart hsrc u β (closedBall (0:ℂ) R) (fun y=>g (y:ℂ)) y0 hfg hi
  refine ⟨sigma,hsigma,?_⟩
  intro κ δ a b hκ hκsigma _hκR hκao _hsmall hδ hδπ hP hleft hright
  let S := fun v : ℂ=>selectedSphere c G χ κ β δ a b v
  have hab := hP.2.1
  have hbh := hP.2.2.1
  have hm := hP.2.2.2.2.2.2.2.2.2.2.2
  have hmid (dl du : ℂ → X) (q : CellBoundary 3) (hq : |CompressionSphere.sh q|≤a) :
      twoCapCompressionMap c dl du κ β (phaseClock δ b) (radialProfile a b) q=
        c ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh q))) := by
    rw [two_cap_middle_eq c dl du hκ β _ _ hm q (hq.trans hab.le)]
    exact roundedCompression_middle_mark c dl hκ β hab hbh q hq
  obtain ⟨qUnit,hUnitMid,hUnitNot,hUnitValue,_hUnitOut⟩ :=
    hNoncap κ δ a b hκ _hκR hκsigma hδ hδπ hP hleft hright cap cap
  have hSvUnit (v : ℂ) : S v qUnit=g (y0:ℂ) :=
    (hmid (maskedParallel G χ v) (maskedParallel G χ (-v)) qUnit hUnitMid.le).trans
      ((hmid cap cap qUnit hUnitMid.le).symm.trans hUnitValue)
  have hOutside (v : ℂ) : ∀ (q : CellBoundary 3) (y : closedBall (0:ℂ) R),
      (S v q=g (y:ℂ) ∧ q∉lowerCore κ∪upperCore κ ↔ q=qUnit ∧ y=y0) := by
    obtain ⟨p,_hpm,_hpn,_hpv,hp⟩ :=
      hNoncap κ δ a b hκ _hκR hκsigma hδ hδπ hP hleft hright
        (maskedParallel G χ v) (maskedParallel G χ (-v))
    have hu : qUnit=p := ((hp qUnit y0).mp ⟨hSvUnit v,hUnitNot⟩).1
    intro q y
    constructor
    · intro h
      obtain ⟨hq,hy⟩ := (hp q y).mp h
      exact ⟨hq.trans hu.symm,hy⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨hSvUnit v,hUnitNot⟩
  obtain ⟨qL,qU,hqLF,hqUF,hqLC,hqUC,hqData,_hqSource,hqPhysical⟩ :=
    actual_masked_cap_sphere_feet (X:=X) cap g (closedBall (0:ℂ) r)
      (isCompact_closedBall _ _) P G Q χ ao κ eta hao hao1 hκ hκao heta
      hsupport es (fun v j=>hmask (oldv v) j) hes hphys c β δ a b hP
  have hL (v : ball (0:ℂ) eta) (j : J) :
      qL v j∈lowerCore κ ∧ CompressionSphere.capCoord (qL v j)=(eR v j).val.1 ∧
      Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (qL v j)) := by
    obtain ⟨_nL,_nU,hcL,_hcU,_htL,_htU,hdL,_hdU,hnL,_hnU,_hvL,_hvU,_hgL,_hgU⟩ := hqData v j
    exact ⟨hdL,hcL.trans (congrArg Prod.fst (heR v j)).symm,hnL⟩
  have hU (v : ball (0:ℂ) eta) (j : J) :
      qU v j∈upperCore κ ∧ CompressionSphere.capCoord (qU v j)=(eR (negParameter v) j).val.1 ∧
      Injective (mfderiv SphereModel IPlane CompressionSphere.capCoord (qU v j)) := by
    obtain ⟨_nL,_nU,_hcL,hcU,_htL,_htU,_hdL,hdU,_hnL,hnU,_hvL,_hvU,_hgL,_hgU⟩ := hqData v j
    exact ⟨hdU,hcU.trans (congrArg Prod.fst (heR (negParameter v) j)).symm,hnU⟩
  let eL (v : ball (0:ℂ) eta) : J ≃ branchSphereHits (S v.val) g R (lowerCore κ) :=
    branchHitEquiv (S v.val) (maskedParallel G χ v.val) g R (lowerCore κ)
      (closed_lower_core_coordinate hκ).1 (closed_lower_core_coordinate hκ).2
      (lower_core_cap_value c G χ ao κ hao hao1 hκ hκao hsupport β δ a b hP hcol v.val)
      (eR v) (qL v) (fun j=>(hL v j).1) (fun j=>(hL v j).2.1)
  let eU (v : ball (0:ℂ) eta) : J ≃ branchSphereHits (S v.val) g R (upperCore κ) :=
    branchHitEquiv (S v.val) (maskedParallel G χ (-v.val)) g R (upperCore κ)
      (closed_upper_core_coordinate hκ).1 (closed_upper_core_coordinate hκ).2
      (upper_core_cap_value c G χ ao κ hao hao1 hκ hκao hsupport β δ a b hP hcol v.val)
      (eR (negParameter v)) (qU v) (fun j=>(hU v j).1) (fun j=>(hU v j).2.1)
  let E (v : ball (0:ℂ) eta) : Option (Sum J J) ≃ expandedSphereHits (S v.val) g R :=
    assembleExpandedIncidences (S v.val) g R κ (eL v) (eU v) qUnit y0
      (hSvUnit v.val) hUnitNot (hOutside v.val)
  have hENone (v : ball (0:ℂ) eta) : (E v none).val=(qUnit,y0) := rfl
  have hESome (v : ball (0:ℂ) eta) (j : Sum J J) :
      (E v (some j)).val.1=Sum.elim (qL v) (qU v) j := by
    cases j <;> rfl
  have hResidualAvoid (v : ball (0:ℂ) eta) (hv : v.val≠0) (j : Sum J J) :
      S v.val (Sum.elim (qL v) (qU v) j)≠g (y0:ℂ) := by
    cases j with
    | inl j =>
      obtain ⟨_nL,_nU,_hcL,_hcU,_htL,_htU,_hdL,_hdU,_hnL,_hnU,hvL,_hvU,_hgL,_hgU⟩ := hqData v j
      intro h
      exact havoid v hv _ (es v j).property.1 (hvL.symm.trans h)
    | inr j =>
      obtain ⟨_nL,_nU,_hcL,_hcU,_htL,_htU,_hdL,_hdU,_hnL,_hnU,_hvL,hvU,_hgL,_hgU⟩ := hqData v j
      intro h
      exact havoid (negParameter v) (neg_ne_zero.mpr hv) _ (es (negParameter v) j).property.1
        (hvU.symm.trans h)
  refine ⟨eta,heta,hetaOld,qUnit,qL,qU,E,hUnitMid,hUnitNot,hENone,?_,hqLC,hqUC,?_,?_⟩
  · intro v j
    refine ⟨hqLF v j,hqUF v j,rfl,?_,rfl,?_,(hL v j).1,(hU v j).1,
      (hL v j).2.2,(hU v j).2.2⟩
    · exact congrArg Prod.snd (heR v j)
    · exact congrArg Prod.snd (heR (negParameter v) j)
  · let _ : Fintype (univ : Set J) := hFinite.fintype
    let _ : Finite J := Finite.of_injective
      (fun j : J=>(⟨j,mem_univ j⟩ : (univ : Set J)))
      (fun _ _ h=>congrArg Subtype.val h)
    intro v
    let _ : Finite (expandedSphereHits (S v.val) g R) := Finite.of_surjective (E v) (E v).surjective
    exact Set.toFinite _
  · intro v hv i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        have he : S v.val qUnit=S v.val (Sum.elim (qL v) (qU v) j) := by
          simpa only [hENone,hESome] using h
        exact False.elim (hResidualAvoid v hv j (he.symm.trans (hSvUnit v.val)))
    | some i =>
      cases j with
      | none =>
        have he : S v.val (Sum.elim (qL v) (qU v) i)=S v.val qUnit := by
          simpa only [hENone,hESome] using h
        exact False.elim (hResidualAvoid v hv i (he.trans (hSvUnit v.val)))
      | some j =>
        apply congrArg some
        apply hqPhysical v hv
        simpa only [hESome] using h

end Poincare4D.ActualExpandedSphereResidualLedger
#print axioms Poincare4D.ActualExpandedSphereResidualLedger.expandedSphereResidualLedgerTarget_holds
