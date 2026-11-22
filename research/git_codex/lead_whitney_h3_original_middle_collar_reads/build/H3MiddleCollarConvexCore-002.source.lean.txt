import H3MiddleCollarConvexRaw
import NativeWhitneyPhysicalSeamCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open Poincare4D.ActualNativeWhitneyPhysicalSeam (nativeWhitneyPhysicalSeamTarget_holds)

namespace Poincare4D.H3.OriginalMiddleEdge

private theorem vertical_slice_jet {F : StripPoint → ℂ × ℂ} {p : StripPoint}
    (h : DifferentiableAt ℝ F p) :
    HasDerivAt (fun y : ℝ => (F (p.1,y)).2) (stripInwardJet F p) p.2 := by
  rcases p with ⟨t,s⟩
  have hSlice : HasDerivAt (fun y => F (t,y)) (fderiv ℝ F (t,s) (0,1)) s :=
    h.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
  exact hSlice.snd

private theorem blend_smooth {J : Set ℝ} {r : ℝ}
    {C M : StripPoint → ℂ × ℂ} {θ : ℝ → ℝ}
    (hC : ContDiffOn ℝ ∞ C (stripRoom J r)) (hM : ContDiffOn ℝ ∞ M (stripRoom J r))
    (hθ : ContDiffOn ℝ ∞ θ J) :
    ContDiffOn ℝ ∞ (convexStripCoordinates C M θ) (stripRoom J r) := by
  have h := hθ.comp contDiff_fst.contDiffOn
    (show MapsTo Prod.fst (stripRoom J r) J from fun _ hp => hp.1)
  exact ((contDiffOn_const.sub h).smul hC).add (h.smul hM)

private theorem blend_inward_jet {C M : StripPoint → ℂ × ℂ} {θ : ℝ → ℝ} {p : StripPoint}
    (hC : DifferentiableAt ℝ C p) (hM : DifferentiableAt ℝ M p)
    (hB : DifferentiableAt ℝ (convexStripCoordinates C M θ) p) :
    stripInwardJet (convexStripCoordinates C M θ) p =
      (1 - θ p.1) • stripInwardJet C p + θ p.1 • stripInwardJet M p := by
  have hc := (vertical_slice_jet hC).const_smul (1 - θ p.1)
  have hm := (vertical_slice_jet hM).const_smul (θ p.1)
  exact (vertical_slice_jet hB).unique (hc.add hm)

private theorem strip_positive_room {J K : Set ℝ} {r : ℝ}
    {B : StripPoint → ℂ × ℂ} {n : ℝ → ℂ}
    (hJ : IsOpen J) (hK : IsCompact K) (hKJ : K ⊆ J) (hr : 0 < r)
    (hB : ContDiffOn ℝ ∞ B (stripRoom J r)) (hn : ContinuousOn n J)
    (hpos : ∀ t ∈ J, 0 < stripNormalProbe (n t) (stripInwardJet B (t,0))) :
    ∃ (V : Set ℝ) (w : ℝ), IsOpen V ∧ K ⊆ V ∧ 0 < w ∧
      stripRoom V w ⊆ stripRoom J r ∧
      ∀ p ∈ stripRoom V w, 0 < stripNormalProbe (n p.1) (stripInwardJet B p) := by
  have hOpen : IsOpen (stripRoom J r) := hJ.prod isOpen_Ioo
  have hJet : ContinuousOn (stripInwardJet B) (stripRoom J r) :=
    ((hB.continuousOn_fderiv_of_isOpen hOpen (by simp)).clm_apply continuousOn_const).snd
  have hN : ContinuousOn (fun p : StripPoint => n p.1) (stripRoom J r) :=
    hn.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  let probe : StripPoint → ℝ := fun p => stripNormalProbe (n p.1) (stripInwardJet B p)
  have hProbe : ContinuousOn probe (stripRoom J r) := by
    change ContinuousOn (fun p : StripPoint =>
      (n p.1).re * (stripInwardJet B p).re + (n p.1).im * (stripInwardJet B p).im) _
    exact ((Complex.continuous_re.comp_continuousOn hN).mul
      (Complex.continuous_re.comp_continuousOn hJet)).add
      ((Complex.continuous_im.comp_continuousOn hN).mul
        (Complex.continuous_im.comp_continuousOn hJet))
  let O := stripRoom J r ∩ probe ⁻¹' Ioi (0 : ℝ)
  have hO : IsOpen O := hProbe.isOpen_inter_preimage hOpen isOpen_Ioi
  have hKO : K ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    rw [mem_singleton_iff] at hy
    change y = 0 at hy
    subst y
    exact ⟨⟨hKJ ht,neg_lt_zero.mpr hr,hr⟩,hpos t (hKJ ht)⟩
  obtain ⟨V,Y,hV,hY,hKV,h0Y,hVY⟩ :=
    generalized_tube_lemma hK (isCompact_singleton : IsCompact ({0} : Set ℝ)) hO hKO
  obtain ⟨w,hw,hWY⟩ := Metric.isOpen_iff.mp hY 0 (h0Y (mem_singleton 0))
  have hSub : stripRoom V w ⊆ O := by
    intro p hp
    apply hVY
    refine ⟨hp.1,hWY ?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact abs_lt.mpr hp.2
  exact ⟨V,w,hV,hKV,hw,hSub.trans inter_subset_left,fun p hp => (hSub hp).2⟩

private theorem strictly_increasing_normal {c d η : ℝ}
    {F : StripPoint → ℂ × ℂ} (hF : ContDiffOn ℝ ∞ F (edgeBand c d η))
    {n : ℝ → ℂ}
    (hPos : ∀ p ∈ edgeBand c d η, 0 < stripNormalProbe (n p.1) (stripInwardJet F p))
    (t : ℝ) (ht : t ∈ Ioo c d) :
    StrictMonoOn (fun y => stripNormalProbe (n t) (F (t,y)).2) (Ioo (-η) η) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact (stripNormalProbe (n t)).continuous.comp_continuousOn
      (hF.continuousOn.snd.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨ht,hy⟩))
  · intro y hy
    have hOpen : IsOpen (edgeBand c d η) := isOpen_Ioo.prod isOpen_Ioo
    have hp : (t,y) ∈ edgeBand c d η := ⟨ht,interior_subset hy⟩
    have hd := (hF.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp)
    have hDerivative : HasDerivAt (fun s => stripNormalProbe (n t) (F (t,s)).2)
        (stripNormalProbe (n t) (stripInwardJet F (t,y))) y :=
      (stripNormalProbe (n t)).hasFDerivAt.comp_hasDerivAt y (vertical_slice_jet hd)
    rw [hDerivative.deriv]
    exact hPos (t,y) hp

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Blend the two physical strip reads in the inverse of the actual middle
tube. Positivity of both actual jets controls the whole normal direction. -/
theorem convex_physical_seam
    {Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞} {W : Set ℂ}
    {room sheet : Set X} {ρ l u : ℝ} {d : ℂ → X} {γ : ℝ → ℂ} {A : ℝ → X}
    (T : nativeMiddleArcChartProperty Φ W room sheet ρ l u d γ A)
    {a b : ℝ} (hab : a ≤ b) {J : Set ℝ} (hK : Icc a b ⊆ J) (hJ : J ⊆ Ioo l u)
    {r : ℝ} {C M : StripPoint → X} {θ : ℝ → ℝ} {n : ℝ → ℂ}
    (overlap : PhysicalStripOverlap Φ A J r C M θ n) :
    convexPhysicalStripResult Φ sheet γ A a b J r C M θ n := by
  obtain ⟨hρ,_,hSource,_,hSheet,hγ,hInj,hReg,hRead⟩ := T
  let B := convexStripCoordinates (Φ.symm ∘ C) (Φ.symm ∘ M) θ
  have hOpen : IsOpen (stripRoom J r) := overlap.time_open.prod isOpen_Ioo
  have hContDiff (F : StripPoint → X)
      (hF : ContMDiffOn 𝓘(ℝ, StripPoint) JFour ∞ F (stripRoom J r))
      (hMap : MapsTo F (stripRoom J r) Φ.target) :
      ContDiffOn ℝ ∞ (Φ.symm ∘ F) (stripRoom J r) := by
    have h := Φ.symm.contMDiffOn.comp hF hMap
    exact ((contMDiff_fst.comp_contMDiffOn h).contDiffOn).prodMk
      ((contMDiff_snd.comp_contMDiffOn h).contDiffOn)
  have hC := hContDiff C overlap.corner_smooth overlap.corner_maps
  have hM := hContDiff M overlap.middle_smooth overlap.middle_maps
  have hB : ContDiffOn ℝ ∞ B (stripRoom J r) := blend_smooth hC hM overlap.cutoff_smooth
  have hAxis (t : ℝ) (ht : t ∈ J) : B (t,0) = (γ t,0) := by
    have h := (hRead t (hJ ht)).2.2.1
    change (1 - θ t) • Φ.symm (C (t,0)) + θ t • Φ.symm (M (t,0)) = (γ t,0)
    rw [(overlap.center t ht).1,(overlap.center t ht).2,h,← add_smul,sub_add_cancel,one_smul]
  have hPos (t : ℝ) (ht : t ∈ J) : 0 < stripNormalProbe (n t) (stripInwardJet B (t,0)) := by
    have h0 : (t,0) ∈ stripRoom J r := ⟨ht,neg_lt_zero.mpr overlap.width_pos,overlap.width_pos⟩
    have hNh := hOpen.mem_nhds h0
    rw [blend_inward_jet ((hC.contDiffAt hNh).differentiableAt (by simp))
      ((hM.contDiffAt hNh).differentiableAt (by simp)) ((hB.contDiffAt hNh).differentiableAt (by simp)),
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    let x := stripNormalProbe (n t) (stripInwardJet (Φ.symm ∘ C) (t,0))
    let y := stripNormalProbe (n t) (stripInwardJet (Φ.symm ∘ M) (t,0))
    change 0 < (1 - θ t) * x + θ t * y
    have hx : 0 < x := (overlap.same_inward_side t ht).1
    have hy : 0 < y := (overlap.same_inward_side t ht).2
    have hw := overlap.cutoff_bounds t ht
    have hle :=
      add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr hw.2))
        (mul_le_mul_of_nonneg_left (min_le_right x y) hw.1)
    have he : (1-θ t) * min x y + θ t * min x y = min x y := by ring
    rw [he] at hle
    exact (lt_min hx hy).trans_le hle
  obtain ⟨V,w,hV,hKV,hw,hSub,hPositive⟩ :=
    strip_positive_room overlap.time_open isCompact_Icc hK overlap.width_pos
      hB overlap.probe_continuous hPos
  have hVJ : V ⊆ J := fun t ht =>
    (hSub (show (t,0) ∈ stripRoom V w from ⟨ht,neg_lt_zero.mpr hw,hw⟩)).1
  have hNu : ContinuousOn (fun t => stripInwardJet B (t,0)) V :=
    (((hB.continuousOn_fderiv_of_isOpen hOpen (by simp)).clm_apply continuousOn_const).snd).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hSub (show (t,0) ∈ stripRoom V w from ⟨ht,neg_lt_zero.mpr hw,hw⟩))
  have hNonzero (t : ℝ) (ht : t ∈ V) : stripInwardJet B (t,0) ≠ 0 := by
    intro hz
    have hp := hPos t (hVJ ht)
    rw [hz, map_zero] at hp
    exact (lt_irrefl _ hp)
  have hAxisSource (t : ℝ) (ht : t ∈ Icc a b) : (γ t,0) ∈ Φ.source := by
    rw [hSource]
    exact ⟨(hRead t (hJ (hK ht))).1,mem_ball_self hρ⟩
  have assembled := nativeWhitneyPhysicalSeamTarget_holds X Φ sheet a b w V γ
    (fun t => stripInwardJet B (t,0)) (fun _ => 0) B B hab hV hKV hw hSheet
    hAxisSource (hInj.mono (hK.trans hJ)) (hγ.mono (hVJ.trans hJ)) hNu
    (fun t ht => ⟨hReg t (hJ (hVJ ht)),hNonzero t ht⟩)
    contDiffOn_const (hB.mono hSub) (hB.mono hSub)
    (fun t ht => ⟨hAxis t (hVJ ht),hAxis t (hVJ ht)⟩) (by intro t ht; exact ⟨rfl,rfl⟩)
  obtain ⟨c,e,η,hc,he,hη,_,_,hBand,hSm,hEmb,hRank,hInverse,hInc,hEdge,_,_⟩ := assembled
  have hCoordIdentity : (fun p : StripPoint => (1 - (0 : ℝ)) • B p + (0 : ℝ) • B p) = B := by
    funext p
    simp
  rw [hCoordIdentity] at hSm hEmb hRank hInverse hInc hEdge
  let band := edgeBand c e η
  let P := Φ ∘ B
  have hBsub : band ⊆ stripRoom J r := hBand.trans hSub
  have hAxisRead (t : ℝ) (ht : t ∈ Ioo c e) : P (t,0) = A t ∧ Φ.symm (P (t,0)) = (γ t,0) := by
    have h0 : (t,0) ∈ band := ⟨ht,neg_lt_zero.mpr hη,hη⟩
    have htJ := (hBsub h0).1
    exact ⟨(hEdge t ht).1.trans (hRead t (hJ htJ)).2.1,
      (hInverse (t,0) h0).2.2.trans (hAxis t htJ)⟩
  have hMono (t : ℝ) (ht : t ∈ Ioo c e) : StrictMonoOn
      (fun y => stripNormalProbe (n t) (Φ.symm (P (t,y))).2) (Ioo (-η) η) := by
    have hh := strictly_increasing_normal (hB.mono hBsub) (fun p hp => hPositive p (hBand hp)) t ht
    intro y hy z hz hyz
    have hyRead : Φ.symm (P (t,y)) = B (t,y) := (hInverse (t,y) ⟨ht,hy⟩).2.2
    have hzRead : Φ.symm (P (t,z)) = B (t,z) := (hInverse (t,z) ⟨ht,hz⟩).2.2
    change stripNormalProbe (n t) (Φ.symm (P (t,y))).2 <
      stripNormalProbe (n t) (Φ.symm (P (t,z))).2
    rw [hyRead,hzRead]
    exact hh hy hz hyz
  have hZero (t : ℝ) (ht : t ∈ Ioo c e) :
      stripNormalProbe (n t) (Φ.symm (P (t,0))).2 = 0 := by
    rw [(hAxisRead t ht).2, map_zero]
  refine ⟨c,e,η,hc,he,hη,hBsub,hSm,hEmb,hRank,hInverse,hInc,hAxisRead,?_,?_,hMono,?_,?_⟩
  · intro p hp hθ
    change Φ ((1 - θ p.1) • Φ.symm (C p) + θ p.1 • Φ.symm (M p)) = C p
    rw [hθ,sub_zero,one_smul,zero_smul,add_zero]
    exact Φ.right_inv (overlap.corner_maps (hBsub hp))
  · intro p hp hθ
    change Φ ((1 - θ p.1) • Φ.symm (C p) + θ p.1 • Φ.symm (M p)) = M p
    rw [hθ,sub_self,zero_smul,one_smul,zero_add]
    exact Φ.right_inv (overlap.middle_maps (hBsub hp))
  · intro p hp
    have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_lt_zero.mpr hη,hη⟩
    have eq := (hMono p.1 hp.1).lt_iff_lt h0 hp.2
    rwa [hZero p.1 hp.1] at eq
  · intro p hp
    have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_lt_zero.mpr hη,hη⟩
    have eq := (hMono p.1 hp.1).lt_iff_lt hp.2 h0
    rwa [hZero p.1 hp.1] at eq

end Poincare4D.H3.OriginalMiddleEdge
