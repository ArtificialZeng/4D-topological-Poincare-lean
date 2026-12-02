import H1I3OriginalLowerNormalSection
import H1I3NativeUpperInwardField
import H1I3AlongFieldCutover

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3RelativeNormal
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

theorem upper_angular_on_side {t : ℝ} (ht : t ∈ Icc (1/2) 1) :
    actualAngular E K t ∈ sideSet U s := by
  let u : I := ⟨2*(1-t),by linarith [ht.2],by linarith [ht.1]⟩
  have hu : upperPhase u = t := by dsimp [upperPhase,u]; ring
  change angularRead E.improved.lower K.upper t ∈ sideSet U s
  rw [← hu,angularRead_upper]
  exact (K.upper_side_band u).1

theorem angular_shift_one (t : ℝ) :
    actualAngular E K (t-1) = actualAngular E K t := by
  have h := angularRead_periodic E.improved.lower K.upper (t-1)
  rw [sub_add_cancel] at h
  exact h.symm

abbrev angularDepthDerivative (t : ℝ) : NativeVector →L[ℝ] ℝ :=
  mfderiv nativeModel 𝓘(ℝ) (sideDepth U s) (actualAngular E K t)

private theorem cutover_unit {a b t : ℝ} (f g : ℝ → NativeVector)
    (J : NativeVector →L[ℝ] ℝ) (hf : J (f t) = 1) (hg : J (g t) = 1) :
    J (cutover a b f g t) = 1 := by
  simp [cutover,blend,map_add,map_smul,hf,hg]

/-- An exact smooth field on an open interval containing a full angular
turn, with a matched seam and native cap derivative one on the upper arc. -/
theorem original_angular_normal_field :
    ∃ (δ : ℝ), 0 < δ ∧ δ < 1/8 ∧ ∃ v : ℝ → NativeVector,
      ContMDiffOn 𝓘(ℝ) nativeModel.tangent ∞
        (fun t => (⟨actualAngular E K t,v t⟩ : TangentBundle nativeModel (W U)))
        (Ioo (-δ) (1+δ)) ∧
      (∀ t ∈ Icc 0 1, v t ∉ LinearMap.range
        (mfderiv 𝓘(ℝ) nativeModel (actualAngular E K) t).toLinearMap) ∧
      (∀ t ∈ Icc (1/2) 1, angularDepthDerivative E K t (v t) = 1) ∧
      EqOn v (leftAngularRadial T) (Ioo (-δ) δ) ∧
      EqOn v (rightAngularRadial T) (Ioo (1/2-δ) (1/2+δ)) ∧
      (∀ t ∈ Ioo (-δ) δ, v (t+1) = v t) := by
  obtain ⟨f,hf,hfl,hfr⟩ := original_lower_relative_normal_section E K
  obtain ⟨g,hg,hgd⟩ := native_inward_field_on_side
    (p := q) (K.upper.target ▸ (K.upper_side_band 1).1)
    (c := actualAngular E K) (O := Ioo (1/2) 1) (angular_smooth E K).contMDiffOn
    (fun t ht => upper_angular_on_side E K (Ioo_subset_Icc_self ht))
  let δ := T.ε/64
  have hδ : 0 < δ := by dsimp [δ]; linarith [T.ε_pos]
  have hδs : δ < 1/8 := by dsimp [δ]; linarith [T.ε_small]
  have hδtip : 2*δ < T.ε/8 := by dsimp [δ]; linarith [T.ε_pos]
  have hδkeep : δ < T.ε/32 := by dsimp [δ]; linarith [T.ε_pos]
  let k (t : ℝ) := f (t-1)
  let F := cutover (1/2+δ) (1/2+2*δ) f g
  let V := cutover (1-2*δ) (1-δ) F k
  have hL : ContMDiffOn 𝓘(ℝ) nativeModel.tangent ∞
      (fun t => (⟨actualAngular E K t,f t⟩ : TangentBundle nativeModel (W U)))
      (Ioo (-δ) (1/2+T.ε/8)) :=
    hf.1.mono (fun t ht => ⟨by linarith [ht.1,T.ε_pos],ht.2⟩)
  have hk : ContMDiffOn 𝓘(ℝ) nativeModel.tangent ∞
      (fun t => (⟨actualAngular E K t,k t⟩ : TangentBundle nativeModel (W U)))
      (Ioo (1-T.ε/8) (1+δ)) := by
    have h' := hf.1.comp ((contDiff_id.sub (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (1:ℝ))).contMDiff.contMDiffOn)
      (fun t (ht : t ∈ Ioo (1-T.ε/8) (1+δ)) =>
        show t-1 ∈ Ioo (-T.ε/8) (1/2+T.ε/8) from
          ⟨by linarith [ht.1],by linarith [ht.2,T.ε_pos]⟩)
    exact h'.congr (fun t _ => Bundle.TotalSpace.ext (angular_shift_one E K t).symm HEq.rfl)
  have hF : ContMDiffOn 𝓘(ℝ) nativeModel.tangent ∞
      (fun t => (⟨actualAngular E K t,F t⟩ : TangentBundle nativeModel (W U))) (Ioo (-δ) 1) :=
    smooth_along_cutover (by linarith) (by linarith [T.ε_small]) (by linarith)
      (by linarith) (by dsimp [δ]; linarith [T.ε_pos]) hL hg
  have hV : ContMDiffOn 𝓘(ℝ) nativeModel.tangent ∞
      (fun t => (⟨actualAngular E K t,V t⟩ : TangentBundle nativeModel (W U)))
      (Ioo (-δ) (1+δ)) :=
    smooth_along_cutover (by dsimp [δ]; linarith [T.ε_small]) (by linarith)
      (by dsimp [δ]; linarith [T.ε_pos]) (by linarith) (by linarith) hF hk
  have h12 : (1/2:ℝ)+2*δ < 1-2*δ := by linarith
  have hVl {t : ℝ} (ht : t ≤ 1/2+δ) : V t = f t := by
    exact (cutover_left (by linarith) (ht.trans (by linarith)) F k).trans
      (cutover_left (by linarith) ht f g)
  have hVr {t : ℝ} (ht : 1-δ ≤ t) : V t = k t :=
    cutover_right (by linarith) ht F k
  have hdF : ∀ t ∈ Ico (1/2) 1, angularDepthDerivative E K t (F t) = 1 := by
    intro t ht
    rcases le_or_gt t (1/2+δ) with h | h
    · rw [show F t = f t from cutover_left (by linarith) h f g,
        hfr (show 1/2-T.ε/32 ≤ t by linarith [ht.1,T.ε_pos])]
      exact (right_angular_normal_jet E K).2 t
        ⟨by linarith [ht.1,T.ε_pos],by linarith [T.ε_pos]⟩
    rcases le_or_gt (1/2+2*δ) t with h' | h'
    · rw [show F t = g t from cutover_right (by linarith) h' f g]
      exact hgd t ⟨by linarith,ht.2⟩
    have hf' : angularDepthDerivative E K t (f t) = 1 := by
      rw [hfr (show 1/2-T.ε/32 ≤ t by linarith [ht.1,T.ε_pos])]
      exact (right_angular_normal_jet E K).2 t
        ⟨by linarith [ht.1,T.ε_pos],by linarith [T.ε_pos]⟩
    exact cutover_unit f g _ hf' (hgd t ⟨by linarith,ht.2⟩)
  have hdk : ∀ t ∈ Icc (1-2*δ) 1, angularDepthDerivative E K t (k t) = 1 := by
    intro t ht
    have he := hfl (show t-1 ≤ T.ε/32 by linarith [ht.2,T.ε_pos])
    have hd := (left_angular_normal_jet E K).2 (t-1)
      ⟨by linarith [ht.1,T.ε_pos],by linarith [ht.2,T.ε_pos]⟩
    change mfderiv nativeModel 𝓘(ℝ) (sideDepth U s) (actualAngular E K t) (f (t-1)) = 1
    rw [he]
    exact angular_shift_one E K t ▸ hd
  have hdV : ∀ t ∈ Icc (1/2) 1, angularDepthDerivative E K t (V t) = 1 := by
    intro t ht
    rcases le_or_gt t (1-2*δ) with h | h
    · rw [show V t = F t from cutover_left (by linarith) h F k]
      exact hdF t ⟨ht.1,by linarith⟩
    rcases le_or_gt (1-δ) t with h' | h'
    · rw [hVr h']
      exact hdk t ⟨h.le,ht.2⟩
    exact cutover_unit F k _ (hdF t ⟨ht.1,by linarith⟩) (hdk t ⟨h.le,ht.2⟩)
  refine ⟨δ,hδ,hδs,V,hV,?_,hdV,?_,?_,?_⟩
  · intro t ht
    rcases le_or_gt t (1/2) with h | h
    · rw [hVl (by linarith)]
      exact hf.2 t ⟨by linarith [ht.1,T.ε_pos],by linarith [T.ε_pos]⟩
    · have hd := hdV t ⟨h.le,ht.2⟩
      have hside := upper_angular_on_side E K ⟨h.le,ht.2⟩
      let d := (sideDepth U s) ∘ actualAngular E K
      have hmin : d t = 0 := (sideDepth_zero_iff s _).mpr hside
      have hm : IsLocalMin d t := Filter.Eventually.of_forall fun x =>
        hmin.symm ▸ sideDepth_nonneg s (actualAngular E K x)
      have hd0 := hm.fderiv_eq_zero
      have hc := mfderiv_comp t ((sideDepth_smooth U s).mdifferentiableAt (by simp))
        ((angular_smooth E K).mdifferentiableAt (by simp))
      have hzero : (angularDepthDerivative E K t).comp
          (mfderiv 𝓘(ℝ) nativeModel (actualAngular E K) t) = 0 := by
        have hd' : mfderiv 𝓘(ℝ) 𝓘(ℝ) d t = 0 := by
          rw [mfderiv_eq_fderiv]
          exact hd0
        exact hc.symm.trans hd' 
      rintro ⟨w,hw⟩
      have ee := congrArg (fun a : ℝ →L[ℝ] ℝ => a w) hzero
      exact (zero_ne_one : (0:ℝ) ≠ 1) (ee.symm.trans ((congrArg (angularDepthDerivative E K t) hw).trans hd))
  · intro t ht
    exact (hVl (by linarith [ht.2])).trans (hfl (show t ≤ T.ε/32 by linarith [ht.2,T.ε_pos]))
  · intro t ht
    exact (hVl ht.2.le).trans (hfr (show 1/2-T.ε/32 ≤ t by linarith [ht.1,T.ε_pos]))
  · intro t ht
    change V (t+1) = V t
    rw [hVr (by linarith [ht.1]),hVl (by linarith [ht.2])]
    dsimp [k]
    rw [add_sub_cancel_right]

end Poincare4D.H1.Handle.I3RelativeNormal
