import NativeWhitneyOriginalEdgeCornerReadLiteral
import NativeWhitneyLensSeamCoordinatesCore
import NativeWhitneySmoothInwardGermCore
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyOriginalEdgeCornerRead
open ManifoldRelativeImmersion (JFour)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open ActualNativeWhitneySmoothInwardGerm
open ActualNativeWhitneyLensSeamCoordinates
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)

private theorem strip_coords_smooth (diskSide : Bool) :
    ContDiff ℝ ∞ (nativeStripCoords diskSide) := by
  cases diskSide
  · exact (contDiff_fst.sub contDiff_snd).prodMk contDiff_snd
  · exact contDiff_snd.prodMk (contDiff_fst.sub contDiff_snd)

/-- The compact overlap is shrunk in the original edge coordinates before the
actual physical corner is read in the same middle tube. -/
theorem nativeWhitneyOriginalEdgeCornerReadTarget_holds :
    nativeWhitneyOriginalEdgeCornerReadTarget := by
  intro X _ _ _ _ S g R Γ Δ rev diskSide c ε hε hεsmall interval time α β H
    hAxes hEdges hH hRead hα hβ Φ W U ρ l u a b d γ hChart hla hab hbu hTrim
  let A : ℝ → X := if diskSide then g ∘ Δ else S ∘ Γ
  let Q : ℝ × ℝ → ℝ × ℝ := nativeStripCoords diskSide ∘ seamToStrip rev
  let C : ℝ × ℝ → ℂ × ℂ := Φ.symm ∘ H ∘ Q
  let N : ℝ → ℂ := fun t =>
    (seamScale rev t)⁻¹ • nativeStripInwardField Φ H diskSide (time t)
  let J : Set ℝ := Ioo l u ∩ time ⁻¹' Ioo (0 : ℝ) ε
  let Ω := nativeStripRoom Φ H ε diskSide
  have hTime : ContDiff ℝ ∞ time := by
    cases rev
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  have hTimeTwice (t : ℝ) : time (time t) = t := by
    cases rev <;> simp [time,seamTime]
  have hJ : IsOpen J := isOpen_Ioo.inter (isOpen_Ioo.preimage hTime.continuous)
  have hKJ : Icc a b ⊆ J := by
    intro t ht
    exact ⟨⟨hla.trans_le ht.1,ht.2.trans_lt hbu⟩,hTrim t ht⟩
  have hTimeBall (t : ℝ) (ht : t ∈ J) : time t ∈ interval := by
    change time t ∈ ball (0 : ℝ) ε
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.2.1]
    exact ht.2.2
  have hScale (t : ℝ) (ht : t ∈ J) : 0 < seamScale rev t := by
    change 0 < 1 - time t
    have h := ht.2.2
    change time t < ε at h
    linarith
  obtain ⟨_,_,_,_,_,_,_,_,hChartRead⟩ := hChart
  obtain ⟨hSphere,hDisk,hSphereNZ,hDiskNZ⟩ :=
    nativeWhitneyOriginalSmoothInwardGermTarget_holds X S g R Γ Δ rev c ε hε
      hAxes hEdges hH hRead hα hβ Φ
  have hGerm : nativeSmoothInwardGermProperty Φ H ε diskSide := by
    cases diskSide
    · exact hSphere
    · exact hDisk
  obtain ⟨_,hBoth⟩ := nativeWhitneyLensSeamCoordinatesTarget_holds
  obtain ⟨⟨ψ,hψSource,_,hψRead,_⟩,hSeamAxis,hVertical,hGeom⟩ := hBoth rev
  obtain ⟨_,_,_,hHomeo,_⟩ := hGeom diskSide ε hεsmall
  have hCornerAxis (t : ℝ) :
      Q (t,0) = if diskSide then (0,time t) else (time t,0) := by
    change nativeStripCoords diskSide (seamToStrip rev (t,0)) = _
    rw [hSeamAxis t]
    cases diskSide <;> simp [nativeStripCoords,time]
  have hPhysicalAxis (t : ℝ) (ht : t ∈ J) : H (Q (t,0)) = A t := by
    rw [hCornerAxis]
    cases diskSide
    · change H (time t,0) = S (Γ t)
      rw [(hEdges _ (hTimeBall t ht)).1,hTimeTwice]
    · change H (0,time t) = g (Δ t)
      rw [(hEdges _ (hTimeBall t ht)).2,hTimeTwice]
  have hAxisOverlap (t : ℝ) (ht : t ∈ J) : (time t,0) ∈ Ω := by
    have hQmem : Q (t,0) ∈ interval ×ˢ interval := by
      rw [hCornerAxis]
      cases diskSide
      · exact ⟨hTimeBall t ht,mem_ball_self hε⟩
      · exact ⟨mem_ball_self hε,hTimeBall t ht⟩
    obtain ⟨_,_,_,hd,hOverlap⟩ := hChartRead t ht.1
    obtain ⟨_,_,_,_,hTarget,_⟩ := hOverlap
    have hD : d (γ t) = A t := hd
    have hA : A t ∈ Φ.target := by
      rw [←hD]
      exact hTarget
    have he : seamToStrip rev (t,0) = (time t,0) := hSeamAxis t
    rw [←he]
    refine ⟨hQmem,?_⟩
    change H (Q (t,0)) ∈ Φ.target
    rw [hPhysicalAxis t ht]
    exact hA
  have hFieldNZ (t : ℝ) (ht : t ∈ J) :
      nativeStripInwardField Φ H diskSide (time t) ≠ 0 := by
    obtain ⟨_,_,_,hd,hOverlap⟩ := hChartRead t ht.1
    cases diskSide
    · apply hSphereNZ d W (γ t) (time t) (hAxisOverlap t ht) hOverlap
      change d (γ t) = S (Γ (time (time t)))
      rw [hTimeTwice]
      exact hd
    · apply hDiskNZ d W (γ t) (time t) (hAxisOverlap t ht) hOverlap
      change d (γ t) = g (Δ (time (time t)))
      rw [hTimeTwice]
      exact hd
  let O : Set (ℝ × ℝ) := (ψ.source ∩ ψ ⁻¹' Ω) ∩ Prod.fst ⁻¹' J
  have hO : IsOpen O :=
    (ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source hGerm.1).inter
      (hJ.preimage continuous_fst)
  have hAxisO : Icc a b ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    have hs0 : s = 0 := mem_singleton_iff.mp hs
    subst s
    have htJ := hKJ ht
    refine ⟨⟨?_,?_⟩,htJ⟩
    · rw [hψSource]
      exact hScale t htJ
    · change ψ (t,0) ∈ Ω
      rw [hψRead,hSeamAxis t]
      exact hAxisOverlap t htJ
  obtain ⟨T,V,hT,hV,hKT,hZeroV,hTV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hAxisO
  obtain ⟨c₀,a',⟨hc₀,ha'⟩,hLeft⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hT.mem_nhds (hKT (left_mem_Icc.mpr hab)))
  obtain ⟨b',c₁,⟨hb',hc₁⟩,hRight⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hT.mem_nhds (hKT (right_mem_Icc.mpr hab)))
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hZeroV (mem_singleton 0)))
  have hTimeT : Ioo c₀ c₁ ⊆ T := by
    intro t ht
    rcases lt_or_ge t a with hta | hat
    · exact hLeft ⟨ht.1,hta.trans ha'⟩
    rcases le_or_gt t b with htb | hbt
    · exact hKT ⟨hat,htb⟩
    · exact hRight ⟨hb'.trans hbt,ht.2⟩
  have hWidth : Ioo (-r) r ⊆ V := by
    intro s hs
    apply hrV
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact abs_lt.mpr hs
  let band : Set (ℝ × ℝ) := Ioo c₀ c₁ ×ˢ Ioo (-r) r
  have hBandO : band ⊆ O := fun _ hp => hTV ⟨hTimeT hp.1,hWidth hp.2⟩
  have hAxisBand (t : ℝ) (ht : t ∈ Ioo c₀ c₁) : (t,0) ∈ band :=
    ⟨ht,neg_lt_zero.mpr hr,hr⟩
  have hBandJ : Ioo c₀ c₁ ⊆ J := fun t ht => (hBandO (hAxisBand t ht)).2
  have hStripMaps : MapsTo (seamToStrip rev) band Ω := by
    intro p hp
    rw [←hψRead]
    exact (hBandO hp).1.2
  have hSquare : MapsTo Q band (interval ×ˢ interval) := fun _ hp => (hStripMaps hp).1
  have hTarget : MapsTo (H ∘ Q) band Φ.target := fun _ hp => (hStripMaps hp).2
  have hStripSmooth : ContDiffOn ℝ ∞ (seamToStrip rev) band := by
    rw [←hψRead]
    exact (ψ.contMDiffOn.mono (fun _ hp => (hBandO hp).1.1)).contDiffOn
  have hQSmooth : ContDiffOn ℝ ∞ Q band :=
    (strip_coords_smooth diskSide).contDiffOn.comp hStripSmooth (mapsTo_univ _ _)
  have hHQ : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ (H ∘ Q) band :=
    hH.comp hQSmooth.contMDiffOn hSquare
  have hCNative : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) TubeModel ∞ C band :=
    Φ.symm.contMDiffOn.comp hHQ hTarget
  have hC : ContDiffOn ℝ ∞ C band :=
    (contMDiff_fst.comp_contMDiffOn hCNative).contDiffOn.prodMk
      (contMDiff_snd.comp_contMDiffOn hCNative).contDiffOn
  have hScaleSmooth : ContDiffOn ℝ ∞ (fun t => (seamScale rev t)⁻¹) (Ioo c₀ c₁) :=
    (contDiff_const.sub hTime).contDiffOn.inv (fun t ht => (hScale t (hBandJ ht)).ne')
  have hN : ContDiffOn ℝ ∞ N (Ioo c₀ c₁) :=
    hScaleSmooth.smul (hGerm.2.2.2.1.comp hTime.contDiffOn
      (fun t ht => hAxisOverlap t (hBandJ ht)))
  refine ⟨c₀,c₁,r,hc₀,hc₁,hr,(fun _ ht => (hBandJ ht).1),hC,hN,?_,?_⟩
  · intro p hp
    have hSQ := hSquare hp
    have hTgt := hTarget hp
    have hSrc : C p ∈ Φ.source := Φ.map_target hTgt
    have hEq : Φ (C p) = H (Q p) := Φ.right_inv hTgt
    have hpRoom : p ∈ seamRoom rev diskSide ε :=
      ⟨hScale p.1 (hBandO hp).2,hSQ⟩
    refine ⟨hSQ,hHomeo p hpRoom,(hRead _ hSQ).1,hTgt,hSrc,hEq,?_⟩
    rw [←hEq]
    have hLocal := PartialDiffeomorph.isLocalDiffeomorphAt TubeModel JFour ∞ Φ hSrc
    exact (hLocal.isInteriorPoint_iff (by simp)).mp BoundarylessManifold.isInteriorPoint
  · intro t ht
    have hTJ := hBandJ ht
    have hpos := hScale t hTJ
    have hC0 : C (t,0) = (γ t,0) := by
      change Φ.symm (H (Q (t,0))) = _
      rw [hPhysicalAxis t hTJ]
      exact (hChartRead t hTJ.1).2.2.1
    refine ⟨hTJ.2,hpos,hC0,?_,smul_ne_zero (inv_ne_zero hpos.ne') (hFieldNZ t hTJ)⟩
    have hBandOpen : IsOpen band := isOpen_Ioo.prod isOpen_Ioo
    have hDiffC := (hC.contDiffAt (hBandOpen.mem_nhds (hAxisBand t ht))).differentiableAt
      (by simp)
    have hSliceC : HasDerivAt (fun s => (C (t,s)).2)
        (fderiv ℝ C (t,0) (0,1)).2 0 :=
      (hDiffC.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))).snd
    let F := nativeStripNormalRead Φ H diskSide
    have hDiffF : DifferentiableAt ℝ F (seamToStrip rev (t,0)) := by
      rw [hSeamAxis t]
      exact (hGerm.2.2.1.contDiffAt (hGerm.1.mem_nhds (hAxisOverlap t hTJ))).differentiableAt
        (by simp)
    have hSlice : HasDerivAt (fun s => seamToStrip rev (t,s)) (0,(seamScale rev t)⁻¹) 0 :=
      (hasDerivAt_const (0 : ℝ) (time t)).prodMk (hVertical t hpos).1
    have hChain := hDiffF.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hSlice
    have hScaleRead :
        fderiv ℝ F (seamToStrip rev (t,0)) (0,(seamScale rev t)⁻¹) = N t := by
      rw [hSeamAxis t]
      have hVec : ((0 : ℝ),(seamScale rev t)⁻¹) =
          (seamScale rev t)⁻¹ • ((0,1) : ℝ × ℝ) := by
        apply Prod.ext <;> simp
      rw [hVec,map_smul]
      rfl
    rw [hScaleRead] at hChain
    exact hSliceC.unique hChain

end Poincare4D.ActualNativeWhitneyOriginalEdgeCornerRead
