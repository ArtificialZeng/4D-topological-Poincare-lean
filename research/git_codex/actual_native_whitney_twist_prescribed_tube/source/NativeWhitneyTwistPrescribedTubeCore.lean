import NativeWhitneyTwistPrescribedTubeTarget
import ExteriorIsolation

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistPrescribedTube
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (complexLens frontierBase)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneyTwistNormalFrame (prescribedDiskCoordinate)
open ActualIntegerFramingObstruction (diskTrivialization diskForward_continuous diskInclusion)
open ActualSmoothNormalTrivialization (basisCoordinate)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualOriginalDiskIsolation (compact_complexLens)

theorem nativeWhitneyTwistPrescribedTubeTarget_holds : nativeWhitneyTwistPrescribedTubeTarget := by
  intro X ι _ _ _ _ S g R E i j D C T F
  let c := prescribedDiskCoordinate C.coordinates C.extension
  have hc : Continuous c :=
    ((diskForward_continuous C.coordinates).comp C.extension_continuous).snd
  have hne (z : complexLens) : c z ≠ 0 := by
    intro h
    have hc1 := F.change_mul z 1
    rw [show prescribedDiskCoordinate C.coordinates C.extension z = 0 from h,zero_mul,
      ← map_zero (F.complexChange z)] at hc1
    exact one_ne_zero ((F.complexChange z).injective hc1)
  let A : (complexLens × ℂ) ≃ₜ (complexLens × ℂ) :=
    { toFun := fun p => (p.1,c p.1 * p.2)
      invFun := fun p => (p.1,p.2 / c p.1)
      left_inv := by
        intro p
        change (p.1,(c p.1 * p.2) / c p.1) = (p.1,p.2)
        rw [mul_div_cancel_left₀ p.2 (hne p.1)]
      right_inv := by
        intro p
        change (p.1,c p.1 * (p.2 / c p.1)) = (p.1,p.2)
        rw [mul_comm (c p.1),div_mul_cancel₀ _ (hne p.1)]
      continuous_toFun := continuous_fst.prodMk ((hc.comp continuous_fst).mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.div (hc.comp continuous_fst) (fun p => hne p.1)) }
  have hA (p : complexLens × ℂ) : A p = (p.1,F.complexChange p.1 p.2) :=
    Prod.ext rfl (F.change_mul p.1 p.2).symm
  let inc : complexLens × ℂ → ℂ × ℂ := Prod.map Subtype.val id
  have hinc : IsEmbedding inc := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have hPar (p : complexLens × ℂ) : prescribedTubeParameter F p = inc (A p) := by
    rw [hA]
    rfl
  have hParam : IsEmbedding (prescribedTubeParameter F) :=
    (funext hPar).symm ▸ hinc.comp A.isEmbedding
  let Q : Set (ℂ × ℂ) := T.room ×ˢ ball 0 T.radius
  have hQ : IsOpen Q := T.room_open.prod isOpen_ball
  have hCoreRoom (z : complexLens) : prescribedTubeParameter F (z,0) ∈ Q := by
    change ((z:ℂ),F.complexChange z 0) ∈ Q
    rw [map_zero]
    exact ⟨T.lens_in_room z.property,mem_ball_self T.radius_pos⟩
  let P := prescribedTubeParameter F ⁻¹' Q
  have hP : IsOpen P := hQ.preimage hParam.continuous
  let _ : CompactSpace complexLens := isCompact_iff_compactSpace.mp compact_complexLens
  obtain ⟨U,V,hU,hV,hUV,h0V,hProd⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set complexLens))
      (isCompact_singleton : IsCompact ({0} : Set ℂ)) hP (by
        rintro ⟨z,v⟩ ⟨_,hv⟩
        have hv0 : v = 0 := mem_singleton_iff.mp hv
        subst v
        exact hCoreRoom z)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0V (mem_singleton 0)))
  let K : Set (complexLens × ℂ) := univ ×ˢ ball 0 r
  have hK : IsOpen K := isOpen_univ.prod isOpen_ball
  have hKQ (p : complexLens × ℂ) (hp : p ∈ K) : prescribedTubeParameter F p ∈ Q :=
    hProd ⟨hUV hp.1,hrV hp.2⟩
  have hLocal (p : complexLens × ℂ) (hp : p ∈ K) :
      ∃ U : Set (complexLens × ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ K ∧
        IsEmbedding (fun q : U => prescribedTubeMap T F q.val) := by
    obtain ⟨Ψ,hΨ,he⟩ := T.local_diffeomorph ⟨prescribedTubeParameter F p,hKQ p hp⟩
    let W := K ∩ prescribedTubeParameter F ⁻¹' Ψ.source
    have hW : IsOpen W := hK.inter (Ψ.open_source.preimage hParam.continuous)
    let emb : W → Ψ.source := fun u => ⟨prescribedTubeParameter F u,u.property.2⟩
    have hemb : IsEmbedding emb :=
      (IsEmbedding.of_comp_iff (f:=emb) IsEmbedding.subtypeVal).mp
        (hParam.comp IsEmbedding.subtypeVal)
    have himg := Ψ.toOpenPartialHomeomorph.isEmbedding_restrict.comp hemb
    have hEq : (fun q : W => prescribedTubeMap T F q.val) =
        (Ψ.source.domRestrict Ψ.toOpenPartialHomeomorph) ∘ emb := by
      funext q
      exact he q.property.2
    exact ⟨W,hW,⟨hp,hΨ⟩,inter_subset_left,hEq.symm ▸ himg⟩
  have hZero (z : complexLens) :
      prescribedTubeMap T F (z,0) = lowerTwistActualDisk D.β C.Ψ C.δ C.m z := by
    change T.map (z,F.complexChange z 0) = _
    rw [map_zero]
    exact T.zero z (T.lens_in_room z.property)
  have hVertical (z : complexLens) (w : ℂ) :
      Submodule.Quotient.mk
        (mfderiv IPlane JFour (fun a => prescribedTubeMap T F (z,a)) 0 w) = F.fiber z w := by
    let L := (F.complexChange z : ℂ →L[ℝ] ℂ)
    let f : ℂ → ℂ × ℂ := fun a => (z,L a)
    have hf0 : f 0 = ((z : ℂ),0) := Prod.ext rfl L.map_zero
    have hConst : HasMFDerivAt IPlane IPlane (fun _ : ℂ => (z:ℂ)) 0 0 :=
      hasMFDerivAt_const (z:ℂ) 0
    have hL : HasMFDerivAt IPlane IPlane (fun a : ℂ => L a) 0 L :=
      L.hasFDerivAt.hasMFDerivAt
    have hf : HasMFDerivAt IPlane (IPlane.prod IPlane) f 0
        ((0 : ℂ →L[ℝ] ℂ).prod L) := hConst.prodMk hL
    have hH : MDifferentiableAt (IPlane.prod IPlane) JFour T.map (f 0) := by
      rw [hf0]
      exact (T.smooth.contMDiffAt (hQ.mem_nhds
        ⟨T.lens_in_room z.property,mem_ball_self T.radius_pos⟩)).mdifferentiableAt (by simp)
    have hj : mfderiv IPlane JFour (fun a => prescribedTubeMap T F (z,a)) 0 w =
        mfderiv (IPlane.prod IPlane) JFour T.map (z,0) (0,L w) := by
      change mfderiv IPlane JFour (T.map ∘ f) 0 w = _
      rw [(hH.hasMFDerivAt.comp 0 hf).mfderiv,hf0]
      rfl
    apply (basisCoordinate (C.coordinates.basis (diskInclusion C.coordinates z))).injective
    change (diskTrivialization C.coordinates ⟨z,Submodule.Quotient.mk
      (mfderiv IPlane JFour (fun a => prescribedTubeMap T F (z,a)) 0 w)⟩).2 =
      (diskTrivialization C.coordinates ⟨z,F.fiber z w⟩).2
    calc
      _ = (diskTrivialization C.coordinates ⟨z,Submodule.Quotient.mk
          (mfderiv (IPlane.prod IPlane) JFour T.map (z,0) (0,L w))⟩).2 :=
        congrArg (fun v => (diskTrivialization C.coordinates ⟨z,Submodule.Quotient.mk v⟩).2) hj
      _ = L w := T.vertical_read z (L w)
      _ = _ := (F.change_read z w).symm
  refine ⟨⟨r,hr,A,hA,hKQ,?_,hLocal,hZero,hVertical,?_⟩⟩
  · exact T.smooth.continuousOn.comp hParam.continuous.continuousOn hKQ
  · intro p
    let z := frontierBase p
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    have hv := (hVertical z (1 : ℂ)).trans (F.first_exact z)
    exact (congrArg (fun v : DiskNormalQuotient d z =>
      (⟨z,v⟩ : NormalTotal d complexLens)) hv).trans (C.extension_frontier p)

end Poincare4D.ActualNativeWhitneyTwistPrescribedTube
#print axioms Poincare4D.ActualNativeWhitneyTwistPrescribedTube.nativeWhitneyTwistPrescribedTubeTarget_holds
