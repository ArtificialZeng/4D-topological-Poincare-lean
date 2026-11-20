import I3CDoubleField
import I3CShortHeight

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.Analysis.ODE
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3AttachingAnnulus I3RelativeNormal I3MarkedAmbient
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T} {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}

theorem marked_boundary_side_or_interior (z : Circle) :
    diskBoundaryRead E K z ∈ sideSet U s ∨ diskBoundaryRead E K z ∈ interiorStratum U := by
  have hz := mem_range_self (f := diskBoundaryRead E K) z
  rw [diskBoundaryRead_range E K] at hz
  have hK (t : I) : K.upper t ∈ sideSet U s := by
    have h := (K.track (1, t)).1
    change K.homotopy.eval 1 t ∈ sideSet U s at h
    rwa [K.homotopy.eval_one] at h
  rcases hz with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [← ht]
    by_cases h₀ : t = 0
    · exact Or.inl (by simpa only [h₀, Path.source] using hK 0)
    by_cases h₁ : t = 1
    · exact Or.inl (by simpa only [h₁, Path.target] using hK 1)
    exact Or.inr (E.improved.lower_nonendpoint_interior t h₀ h₁)
  · exact Or.inl (ht ▸ hK t)

theorem marked_bottom_height_side (z : Circle) (h : haHeight U (diskBoundaryRead E K z) = 0) :
    s = .bottom := by
  have hb : diskBoundaryRead E K z ∈ sideSet U .bottom :=
    (sideDepth_zero_iff .bottom _).mp h
  rcases marked_boundary_side_or_interior (E := E) (K := K) z with hs | hi
  · cases s
    · rfl
    · have ht := (sideDepth_zero_iff .top _).mpr hs
      change 1 - haHeight U (diskBoundaryRead E K z) = 0 at ht
      linarith
  · exact ((Set.disjoint_left.mp (interiorStratum_disjoint_side .bottom)) hi hb).elim

theorem marked_top_height_side (z : Circle) (h : haHeight U (diskBoundaryRead E K z) = 1) :
    s = .top := by
  have ht : diskBoundaryRead E K z ∈ sideSet U .top :=
    (sideDepth_zero_iff .top _).mp (show 1 - haHeight U (diskBoundaryRead E K z) = 0 by rw [h, sub_self])
  rcases marked_boundary_side_or_interior (E := E) (K := K) z with hs | hi
  · cases s
    · have hb := (sideDepth_zero_iff .bottom _).mpr hs
      change haHeight U (diskBoundaryRead E K z) = 0 at hb
      linarith
    · rfl
  · exact ((Set.disjoint_left.mp (interiorStratum_disjoint_side .top)) hi ht).elim

theorem height_column (y : W U) (v : TangentSpace nativeModel y) :
    (mfderiv nativeModel productModel capInProduct y v).2 =
      mfderiv nativeModel 𝓘(ℝ) (haHeight U) y v := by
  have hd := mfderiv_prodMk
    ((haPi_smooth (U := U)).mdifferentiableAt (by simp) (x := y))
    ((haHeight_smooth (U := U)).mdifferentiableAt (by simp) (x := y))
  exact congrArg Prod.snd (DFunLike.congr_fun hd v)

theorem sideDepth_smooth (s : Side) : ContMDiff nativeModel 𝓘(ℝ) ∞ (sideDepth U s) := by
  cases s
  · exact haHeight_smooth
  · exact contMDiff_const.sub haHeight_smooth

theorem topDepth_derivative (y : W U) (v : TangentSpace nativeModel y) :
    mfderiv nativeModel 𝓘(ℝ) (sideDepth U .top) y v =
      -mfderiv nativeModel 𝓘(ℝ) (haHeight U) y v := by
  have hh := (haHeight_smooth (U := U)).mdifferentiableAt (by simp) (x := y)
  have h := mfderiv_sub
    (mdifferentiableAt_const (I := nativeModel) (I' := 𝓘(ℝ)) (x := y) (c := (1 : ℝ))) hh
  change mfderiv nativeModel 𝓘(ℝ) (sideDepth U .top) y = _ at h
  rw [mfderiv_const] at h
  let d : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    mfderiv nativeModel 𝓘(ℝ) (haHeight U) y
  let z : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ := 0
  have he : (mfderiv nativeModel 𝓘(ℝ) (sideDepth U .top) y :
    (Euclidean4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) = z - d := h
  have hz : z - d = -d := zero_sub d
  exact (congrArg (fun F : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ => F v)
    (he.trans hz)).trans (ContinuousLinearMap.neg_apply d v)

/-- The two-sided product flow of the exact extended normal field, restricted to
the same marked initial circle. Positive time enters the physical interior uniformly. -/
structure DoubleFlowRead (S : OriginalMarkedNormalField E K) where
  read : Circle × ℝ → P × ℝ
  smooth : ContMDiff radialModel productModel ∞ read
  initial : ∀ z, read (z,0) = capInProduct (diskBoundaryRead E K z)
  velocity : ∀ z, mfderiv 𝓘(ℝ) productModel (fun t => read (z,t)) 0 1 =
    mfderiv nativeModel productModel capInProduct (diskBoundaryRead E K z) (S.field z).2
  width : ℝ
  width_pos : 0 < width
  enters : ∀ z t, t ∈ Ioc 0 width → (read (z,t)).2 ∈ Ioo 0 1

theorem doubleFlowRead_of_marked_field (S : OriginalMarkedNormalField E K) :
    Nonempty (DoubleFlowRead S) := by
  obtain ⟨Y, hY, hC, hExact⟩ := original_marked_product_extension S
  let hc := exists_globalIntegralCurve_of_compactSupport Y hY hC
  let F (z : Circle × ℝ) := curveAt Y hc (doubledRead E K z.1) z.2
  have hInit (z : Circle) : F (z,0) = doubledRead E K z := curveAt_zero Y hc _
  have hRead : ContMDiff (𝓡 1) productModel ∞ (doubledRead E K) :=
    capInProduct_smooth.comp (diskBoundaryRead_smooth E K)
  have hF : ContMDiff radialModel productModel ∞ F :=
    (contMDiff_globalFlow_joint_of_compactSupport Y hY hC).comp
      (contMDiff_snd.prodMk (hRead.comp contMDiff_fst))
  have hVel (z : Circle) : mfderiv 𝓘(ℝ) productModel (fun t => F (z,t)) 0 1 =
      mfderiv nativeModel productModel capInProduct (diskBoundaryRead E K z) (S.field z).2 := by
    have hz := curveAt_integralCurve Y hc (doubledRead E K z) 0
    have he := DFunLike.congr_fun hz.mfderiv (1 : ℝ)
    change _ = (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (Y (F (z,0)) : Euclidean4 × ℝ)) (1 : ℝ) at he
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at he
    have he' : mfderiv 𝓘(ℝ) productModel (fun t => F (z,t)) 0 1 = Y (F (z,0)) := by
      exact he
    exact he'.trans ((congrArg (fun y : P × ℝ => (Y y : Euclidean4 × ℝ)) (hInit z)).trans (hExact z))
  let f : Circle × ℝ → ℝ := Prod.snd ∘ F
  let g : Circle × ℝ → ℝ := fun z => (Y (F z)).2
  have hSnd : ContMDiff productModel 𝓘(ℝ) ∞ (Prod.snd : P × ℝ → ℝ) := contMDiff_snd
  have hG : Continuous g := by
    let d : TangentBundle productModel (P × ℝ) → TangentBundle 𝓘(ℝ) ℝ :=
      tangentMap productModel 𝓘(ℝ) Prod.snd
    have hd : Continuous d := hSnd.continuous_tangentMap (by simp)
    have he := continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp
        (hd.comp (hY.continuous.comp hF.continuous)))
    convert he using 1
    funext z
    change (Y (F z)).2 = mfderiv productModel 𝓘(ℝ) Prod.snd (F z) (Y (F z))
    rw [mfderiv_snd]
    rfl
  have hDeriv (z : Circle) (t : ℝ) : HasDerivAt (fun t => f (z,t)) (g (z,t)) t := by
    have h := hasDerivAt_df_comp_integralCurve Prod.snd hSnd Y
      (curveAt_integralCurve Y hc (doubledRead E K z)) t
    rw [mfderiv_snd] at h
    exact h
  have hDepth (z : Circle) : f (z,0) = haHeight U (diskBoundaryRead E K z) := by
    change (F (z,0)).2 = _
    rw [hInit]
    rfl
  have hRate (z : Circle) : g (z,0) = mfderiv nativeModel 𝓘(ℝ) (haHeight U)
      (diskBoundaryRead E K z) (S.field z).2 := by
    change (Y (F (z,0))).2 = _
    rw [hInit, hExact]
    exact height_column _ _
  have hLower (z : Circle) (h0 : f (z,0) = 0) : 0 < g (z,0) := by
    rw [hDepth] at h0
    cases s with
    | bottom =>
      have hr := S.inward z ((sideDepth_zero_iff .bottom _).mp h0)
      rw [hRate]
      change mfderiv nativeModel 𝓘(ℝ) (haHeight U) (diskBoundaryRead E K z) (S.field z).2 = 1 at hr
      rw [hr]
      change (0 : ℝ) < 1
      norm_num
    | top => cases marked_bottom_height_side (E := E) (K := K) z h0
  have hUpper (z : Circle) (h1 : f (z,0) = 1) : g (z,0) < 0 := by
    rw [hDepth] at h1
    cases s with
    | bottom => cases marked_top_height_side (E := E) (K := K) z h1
    | top =>
      have hm : diskBoundaryRead E K z ∈ sideSet U .top :=
        (sideDepth_zero_iff .top _).mp
          (show 1 - haHeight U (diskBoundaryRead E K z) = 0 by rw [h1, sub_self])
      have hr : (-(mfderiv nativeModel 𝓘(ℝ) (haHeight U) (diskBoundaryRead E K z)
        (S.field z).2 : ℝ)) = 1 :=
        (topDepth_derivative (diskBoundaryRead E K z) (S.field z).2).symm.trans (S.inward z hm)
      rw [hRate]
      exact neg_pos.mp (hr.symm ▸ (show (0 : ℝ) < 1 by norm_num))
  have hInitialBound (z : Circle) : f (z,0) ∈ Icc 0 1 := by
    rw [hDepth]
    exact (diskBoundaryRead E K z).val.2.property
  obtain ⟨ε, hε, hSmall⟩ := uniform_short_height (f := f) (g := g)
    (continuous_snd.comp hF.continuous) hG hDeriv hInitialBound hLower hUpper
  exact ⟨⟨F, hF, hInit, hVel, ε, hε, hSmall⟩⟩

end Poincare4D.H1.Handle.I3C
