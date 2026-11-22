import H1I3InteriorNormalSplice

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3RelativeNormal
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

abbrev NativeVector := Euclidean4 × EuclideanSpace ℝ (Fin 1)

theorem angular_derivative_injective (t : ℝ) :
    Injective (mfderiv 𝓘(ℝ) nativeModel (actualAngular E K) t) := by
  let A : ℝ →L[ℝ] NativeVector := mfderiv 𝓘(ℝ) nativeModel (actualAngular E K) t
  have h : A 1 ≠ 0 := (angular_regular E K t).2
  intro x y e
  have hmul (u : ℝ) : A u = u • A 1 := by
    rw [← map_smul]
    simp
  exact (smul_left_injective ℝ h) ((hmul x).symm.trans (e.trans (hmul y)))

theorem lower_angular_interior {t : ℝ} (ht : t ∈ Ioo 0 (1/2)) :
    nativeModel.IsInteriorPoint (actualAngular E K t) := by
  let u : I := ⟨2*t,by linarith [ht.1],by linarith [ht.2]⟩
  have he : lowerPhase u = t := by dsimp [lowerPhase,u]; ring
  have hr := angularRead_lower E.improved.lower K.upper u
  change angularRead E.improved.lower K.upper t ∈ nativeModel.interior (W U)
  rw [← he,hr,← physical_interior_native]
  exact E.improved.lower_nonendpoint_interior u
    (fun h => by have e := congrArg Subtype.val h; change 2*t = 0 at e; linarith [ht.1])
    (fun h => by have e := congrArg Subtype.val h; change 2*t = 1 at e; linarith [ht.2])

def leftAngularRadial (T : PreparedTipPair R m b N s L A) (t : ℝ) : NativeVector :=
    signedTipRadial T.leftBox T.leftTangent true (t/T.ε)

def rightAngularRadial (T : PreparedTipPair R m b N s L A) (t : ℝ) : NativeVector :=
    signedTipRadial T.rightBox T.rightTangent false ((t-1/2)/T.ε)

private theorem exact_tip_jet_on_angular_window {w : W U} {G : Set (W U)}
    (C : NativeTipBox U s w G) {v : Euclidean4} (hv : ‖v‖ = C.radius/2)
    (first : Bool) {a : ℝ} :
    let V := Ioo (a-T.ε/8) (a+T.ε/8)
    let param (t : ℝ) := (t-a)/T.ε
    EqOn (actualAngular E K) (fun t => tipStrip C v first (param t,0)) V →
    SmoothTransverseOn (I := nativeModel) (actualAngular E K)
      (fun t => signedTipRadial C v first (param t)) V ∧
    (∀ t ∈ V, mfderiv nativeModel 𝓘(ℝ) (sideDepth U s) (actualAngular E K t)
      (signedTipRadial C v first (param t)) = 1) := by
  dsimp only
  intro hEq
  let V := Ioo (a-T.ε/8) (a+T.ε/8)
  let param (t : ℝ) := (t-a)/T.ε
  have hmap : MapsTo param V tipOpen := by
    intro t ht
    change -1/8 < (t-a)/T.ε ∧ (t-a)/T.ε < 1/8
    rw [lt_div_iff₀ T.ε_pos,div_lt_iff₀ T.ε_pos]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hparam : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ param :=
    ((contDiff_id.sub (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => a)).div_const _).contMDiff
  have hs := (signedTipRadial_smooth C hv first).comp hparam.contMDiffOn hmap
  refine ⟨⟨hs.congr (fun t ht => Bundle.TotalSpace.ext (hEq ht) HEq.rfl),?_⟩,?_⟩
  · intro t ht h
    let f (x : ℝ) := tipStrip C v first (x,0)
    have hfst : ContMDiffOn 𝓘(ℝ) nativeModel ∞ f tipOpen :=
      (tipStrip_smooth C hv first).comp
        ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn)
        (fun t ht => ⟨Ioo_subset_Icc_self ht,le_rfl,by linarith [C.depth_pos]⟩)
    have he : actualAngular E K =ᶠ[𝓝 t] f ∘ param :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun _ h => hEq h)
    have hd := he.mfderiv_eq (I := 𝓘(ℝ)) (I' := nativeModel)
    have hf := (hfst.contMDiffAt (isOpen_Ioo.mem_nhds (hmap ht))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp t hf (hparam.mdifferentiableAt (by simp))
    obtain ⟨u,hu⟩ := h
    have heval := congrArg (fun F : ℝ →L[ℝ] NativeVector => F u) (hd.trans hcomp)
    apply signedTipRadial_transverse C hv first (hmap ht)
    exact ⟨mfderiv 𝓘(ℝ) 𝓘(ℝ) param t u,heval.symm.trans hu⟩
  · intro t ht
    have h := signedTipRadial_inward C hv first (Ioo_subset_Icc_self (hmap ht))
    exact (hEq ht).symm ▸ h

theorem left_angular_normal_jet :
    SmoothTransverseOn (I := nativeModel) (actualAngular E K) (leftAngularRadial T)
      (Ioo (-T.ε/8) (T.ε/8)) ∧
    (∀ t ∈ Ioo (-T.ε/8) (T.ε/8),
      mfderiv nativeModel 𝓘(ℝ) (sideDepth U s) (actualAngular E K t) (leftAngularRadial T t) = 1) := by
  have h := exact_tip_jet_on_angular_window E K T.leftBox T.left_norm true (a := 0) (by
      intro t ht
      have ht' : t ∈ Ioo (-T.ε/4) (T.ε/4) := by
        exact ⟨by linarith [ht.1,T.ε_pos],by linarith [ht.2,T.ε_pos]⟩
      simpa only [sub_zero] using (left_signed_seam E K ht').trans
        (tipStrip_base T.leftBox T.leftTangent true (t/T.ε)).symm)
  have ev : (fun t : ℝ => (signedTipRadial T.leftBox T.leftTangent true ((t-0)/T.ε)
      : NativeVector)) = leftAngularRadial T := by
    funext t
    exact congrArg (fun w : ℝ => (signedTipRadial T.leftBox T.leftTangent true w : NativeVector))
      (congrArg (fun x : ℝ => x/T.ε) (sub_zero t))
  have eA : Ioo (0-T.ε/8) (0+T.ε/8) = Ioo (-T.ε/8) (T.ε/8) := by
    rw [zero_sub,zero_add,neg_div]
  change (SmoothTransverseOn (I := nativeModel) (actualAngular E K) _ (Ioo (0-T.ε/8) (0+T.ε/8)) ∧
    _) at h
  rw [ev,eA] at h
  exact ⟨h.1,fun t ht => (congrFun ev t) ▸ h.2 t ht⟩

theorem right_angular_normal_jet :
    SmoothTransverseOn (I := nativeModel) (actualAngular E K) (rightAngularRadial T)
      (Ioo (1/2-T.ε/8) (1/2+T.ε/8)) ∧
    (∀ t ∈ Ioo (1/2-T.ε/8) (1/2+T.ε/8),
      mfderiv nativeModel 𝓘(ℝ) (sideDepth U s) (actualAngular E K t) (rightAngularRadial T t) = 1) := by
  exact exact_tip_jet_on_angular_window E K T.rightBox T.right_norm false (a := 1/2) (by
    intro t ht
    have ht' : t ∈ Ioo (1/2-T.ε/4) (1/2+T.ε/4) := by
      exact ⟨by linarith [ht.1,T.ε_pos],by linarith [ht.2,T.ε_pos]⟩
    exact (right_signed_seam E K ht').trans
      (tipStrip_base T.rightBox T.rightTangent false ((t-1/2)/T.ε)).symm)

/-- A smooth section of the normal quotient on the complete lower phase,
lifted to the original native tangent bundle with both signed representatives fixed. -/
theorem original_lower_relative_normal_section :
    ∃ v : ℝ → NativeVector,
      SmoothTransverseOn (I := nativeModel) (actualAngular E K) v
        (Ioo (-T.ε/8) (1/2+T.ε/8)) ∧
      EqOn v (leftAngularRadial T) (Iic (T.ε/32)) ∧
      EqOn v (rightAngularRadial T) (Ici (1/2-T.ε/32)) := by
  have hDim : 3 ≤ Module.finrank ℝ (NativeVector) := by
    norm_num [NativeVector,Euclidean4,Module.finrank_prod,finrank_euclideanSpace_fin]
  let G := GoodNormalGerm (I := nativeModel) (actualAngular E K)
  have ha : -(T.ε)/8 < T.ε/32 := by linarith [T.ε_pos]
  have hab : T.ε/32 < 1/2-T.ε/32 := by linarith [T.ε_small]
  have hb : 1/2-T.ε/32 < 1/2+T.ε/8 := by linarith [T.ε_pos]
  have hI {t : ℝ} (ht : t ∈ Ioo (T.ε/32) (1/2-T.ε/32)) : t ∈ Ioo 0 (1/2) :=
    ⟨by linarith [ht.1,T.ε_pos],by linarith [ht.2,T.ε_pos]⟩
  obtain ⟨v,hv,hleft,hright⟩ := relative_interval_section G
    (fun h h' => goodNormalGerm_locality _ h h') ha hab hb
    (fun t ht => goodNormalGerm_of_interior (angular_smooth E K) hDim
      (lower_angular_interior E K (hI ht)) (angular_derivative_injective E K t))
    (fun t ht f g hf hg d hd => splice_goodNormalGerm_of_interior (angular_smooth E K) hDim
      (lower_angular_interior E K (hI ht)) (angular_derivative_injective E K t) hf hg hd)
    (goodNormalGerm_open _) (leftAngularRadial T) (rightAngularRadial T) (by
      refine ⟨T.ε/16,⟨by linarith [T.ε_pos],by linarith [T.ε_small]⟩,?_⟩
      intro t ht
      exact ⟨Ioo (-T.ε/8) (T.ε/8),isOpen_Ioo,⟨ht.1,by linarith [ht.2,T.ε_pos]⟩,(left_angular_normal_jet E K).1⟩)
    (by
      refine ⟨1/2-T.ε/16,⟨by linarith [T.ε_small],by linarith [T.ε_pos]⟩,?_⟩
      intro t ht
      exact ⟨Ioo (1/2-T.ε/8) (1/2+T.ε/8),isOpen_Ioo,⟨by linarith [ht.1,T.ε_pos],ht.2⟩,(right_angular_normal_jet E K).1⟩)
  exact ⟨v,smoothTransverseOn_of_germs _ _ _ hv,hleft,hright⟩

end Poincare4D.H1.Handle.I3RelativeNormal
