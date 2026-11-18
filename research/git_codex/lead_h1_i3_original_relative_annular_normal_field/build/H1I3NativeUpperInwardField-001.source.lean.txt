import H1I3InteriorNormalCoordinates

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3RelativeNormal
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side}

/-- A single native half-product write covers the whole selected side. -/
theorem native_side_write_covers_side {p : W U} (hp : p ∈ sideSet U s) :
    ∃ W₀ : NativeSideWrite U s p, ∀ y ∈ sideSet U s, haPi U y ∈ W₀.base := by
  cases s with
  | bottom =>
    exact ⟨⟨univ,isOpen_univ,mem_univ _,haIb U,haIb_continuous.continuousOn,
      haIb_smooth,fun _ _ => rfl,fun q hq => haHeight_haIb q hq.2.1 hq.2.2.le⟩,fun _ _ => trivial⟩
  | top =>
    obtain ⟨v,rfl⟩ := hp
    let e := openSubtypePartialDiffeomorph (𝓘(ℝ,Euclidean4)) U ⟨v⟩
    have ht : e.target = (U : Set P) := openSubtypePartialDiffeomorph_target _ _ _
    have hb {x : P} (hx : x ∈ (U : Set P)) : x ∈ e.symm.source := by
      change x ∈ e.target
      rwa [ht]
    let f : P × ℝ → ↥U × ℝ := fun z => (e.symm z.1,z.2)
    have hs : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ))
        (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) ∞ f ((U : Set P) ×ˢ Ico 0 (1/2)) :=
      (e.symm.contMDiffOn.comp contMDiffOn_fst (fun _ h => hb h.1)).prodMk contMDiffOn_snd
    have hc : ContinuousOn f ((U : Set P) ×ˢ univ) :=
      (e.symm.contMDiffOn.continuousOn.comp continuous_fst.continuousOn
        (fun _ h => hb h.1)).prodMk continuous_snd.continuousOn
    have he : Continuous (haIt U) := by unfold haIt; fun_prop
    let wr := haIt U ∘ f
    have hw : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ wr
        ((U : Set P) ×ˢ Ico 0 (1/2)) :=
      (haIt_smooth (U := U)).comp hs
        (fun z hz => ⟨mem_univ _,hz.2.1,hz.2.2.le.trans (by norm_num)⟩)
    refine ⟨⟨U,U.isOpen,v.property,wr,he.comp_continuousOn hc,hw,?_,?_⟩,?_⟩
    · intro z hz
      change (e.symm z.1).val = z.1
      exact e.right_inv (hb hz.1)
    · intro z hz
      change 1-haHeight U (haIt U (f z)) = z.2
      rw [haHeight_haIt _ hz.2.1 (hz.2.2.le.trans (by norm_num))]
      ring
    · rintro _ ⟨q,rfl⟩
      exact q.property

private abbrev sideModel := (𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ)

private def sideRadial {p : W U} (C : NativeSideWrite U s p) (x : P) :
    TangentSpace nativeModel (C.write (x,0)) :=
  mfderivWithin sideModel nativeModel C.write (C.base ×ˢ Icc 0 (1/4)) (x,0) (0,1)

private theorem sideRadial_depth {p : W U} (C : NativeSideWrite U s p) {x : P}
    (hx : x ∈ C.base) :
    mfderiv nativeModel 𝓘(ℝ) (sideDepth U s) (C.write (x,0)) (sideRadial C x) = 1 := by
  let J := Icc (0:ℝ) (1/4)
  let Q := C.base ×ˢ J
  let g (r : ℝ) := (x,r)
  let L : ℝ →L[ℝ] Euclidean4 × ℝ := (0 : ℝ →L[ℝ] Euclidean4).prod 1
  have h0 : (0:ℝ) ∈ J := by norm_num [J]
  have hu := ((uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1/4)).uniqueMDiffOn) 0 h0
  have hmap : MapsTo g J Q := fun _ ht => ⟨hx,ht⟩
  have hg : HasMFDerivAt 𝓘(ℝ) sideModel g 0 L :=
    (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ,Euclidean4)) (x := (0:ℝ)) (c := x)).prodMk
      (hasMFDerivAt_id (I := 𝓘(ℝ)) (0:ℝ))
  have hs : Q ⊆ C.base ×ˢ Ico (0:ℝ) (1/2) :=
    fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans_lt (by norm_num)⟩
  have hW := (C.smooth_write.mono hs).mdifferentiableOn (by simp) _ (hmap h0)
  have hD := (sideDepth_smooth U s).mdifferentiableAt (by simp) (x := C.write (x,0))
  have hc := mfderivWithin_comp 0 hW hg.mdifferentiableAt.mdifferentiableWithinAt hmap hu
  rw [hg.hasMFDerivWithinAt.mfderivWithin hu] at hc
  have hh := mfderiv_comp_mfderivWithin 0 hD
    (hW.comp 0 hg.mdifferentiableAt.mdifferentiableWithinAt hmap) hu
  rw [hc] at hh
  have he : EqOn ((sideDepth U s) ∘ (C.write ∘ g)) id J := fun t ht =>
    C.depth_exact (x,t) ⟨hx,ht.1,ht.2.trans_lt (by norm_num)⟩
  rw [mfderivWithin_congr_of_mem he h0,mfderivWithin_id hu] at hh
  have eq := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hh.symm
  exact eq

private theorem sideRadial_smooth {p : W U} (C : NativeSideWrite U s p) {c : ℝ → W U}
    {O : Set ℝ} (hc : ContMDiffOn 𝓘(ℝ) nativeModel ∞ c O)
    (hSide : MapsTo c O (sideSet U s)) (hBase : ∀ y ∈ sideSet U s, haPi U y ∈ C.base) :
    ContMDiffOn 𝓘(ℝ) nativeModel.tangent ∞
      (fun t => (⟨c t,sideRadial C (haPi U (c t))⟩ : TangentBundle nativeModel (W U))) O := by
  let Q := C.base ×ˢ Icc (0:ℝ) (1/4)
  let atZero (t : ℝ) : TangentBundle sideModel (P × ℝ) := ⟨(haPi U (c t),0),(0,1)⟩
  have hQ : UniqueMDiffOn sideModel Q := C.base_open.uniqueMDiffOn.prod
    ((uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1/4)).uniqueMDiffOn)
  have hW : ContMDiffOn sideModel nativeModel ∞ C.write Q :=
    C.smooth_write.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.trans_lt (by norm_num)⟩)
  have hP : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ,Euclidean4) ∞ ((haPi U) ∘ c) O :=
    haPi_smooth.comp_contMDiffOn hc
  have hv₁ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Euclidean4)).tangent ∞
      (fun t => (⟨haPi U (c t),0⟩ : TangentBundle 𝓘(ℝ,Euclidean4) P)) O :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ,Euclidean4))).comp_contMDiffOn hP
  have hv₂ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ)).tangent ∞
      (fun _ : ℝ => (⟨0,1⟩ : TangentBundle 𝓘(ℝ) ℝ)) O := contMDiffOn_const
  have hh : ContMDiffOn 𝓘(ℝ) sideModel.tangent ∞ atZero O :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓘(ℝ))
      (M := P) (M' := ℝ)).comp_contMDiffOn (hv₁.prodMk hv₂)
  have H := (hW.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hQ).comp hh
    (fun t ht => show (haPi U (c t),0) ∈ Q from ⟨hBase _ (hSide ht),by norm_num⟩)
  refine H.congr (fun t ht => ?_)
  have hmap : (haPi U (c t),0) ∈ C.base ×ˢ Ico (0:ℝ) (1/2) :=
    ⟨hBase _ (hSide ht),by norm_num⟩
  have hz := C.depth_exact _ hmap
  have he : C.write (haPi U (c t),0) = c t :=
    sideDepth_injective_base s (C.base_exact _ hmap)
      (hz.trans ((sideDepth_zero_iff s _).mpr (hSide ht)).symm)
  exact Bundle.TotalSpace.ext he.symm HEq.rfl

/-- A single smooth inward vector field along any smooth read in the
selected side, obtained from its actual native half-product. -/
theorem native_inward_field_on_side {p : W U} (hp : p ∈ sideSet U s)
    {c : ℝ → W U} {O : Set ℝ} (hc : ContMDiffOn 𝓘(ℝ) nativeModel ∞ c O)
    (hSide : MapsTo c O (sideSet U s)) :
    ∃ v : ℝ → TangentSpace nativeModel p,
      ContMDiffOn 𝓘(ℝ) nativeModel.tangent ∞
        (fun t => (⟨c t,v t⟩ : TangentBundle nativeModel (W U))) O ∧
      ∀ t ∈ O, mfderiv nativeModel 𝓘(ℝ) (sideDepth U s) (c t) (v t) = 1 := by
  obtain ⟨C,hC⟩ := native_side_write_covers_side hp
  refine ⟨fun t => sideRadial C (haPi U (c t)),sideRadial_smooth C hc hSide hC,?_⟩
  intro t ht
  have hx := hC _ (hSide ht)
  have hmap : (haPi U (c t),0) ∈ C.base ×ˢ Ico (0:ℝ) (1/2) := ⟨hx,by norm_num⟩
  have he : C.write (haPi U (c t),0) = c t :=
    sideDepth_injective_base s (C.base_exact _ hmap)
      ((C.depth_exact _ hmap).trans ((sideDepth_zero_iff s _).mpr (hSide ht)).symm)
  exact he ▸ sideRadial_depth C hx

end Poincare4D.H1.Handle.I3RelativeNormal
