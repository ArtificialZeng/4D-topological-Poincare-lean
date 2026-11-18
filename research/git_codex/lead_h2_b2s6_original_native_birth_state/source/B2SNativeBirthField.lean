import B2SBirthLocalField

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Bundle TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.B2S

section Blend

variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E5 H} [IsManifold I ∞ M]

private def birthFieldBlend (θ : M → ℝ) (A B : (x : M) → TangentSpace I x)
    (x : M) : TangentSpace I x :=
  (1 - θ x) • A x + θ x • B x

private theorem contMDiffOn_birthFieldBlend {θ : M → ℝ}
    {A B : (x : M) → TangentSpace I x} {O : Set M}
    (hθ : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ θ O)
    (hA : ContMDiffOn I (I.prod 𝓘(ℝ,E5)) ∞ (fun x => (⟨x,A x⟩ : TangentBundle I M)) O)
    (hB : ContMDiffOn I (I.prod 𝓘(ℝ,E5)) ∞ (fun x => (⟨x,B x⟩ : TangentBundle I M)) O) :
    ContMDiffOn I (I.prod 𝓘(ℝ,E5)) ∞
      (fun x => (⟨x,birthFieldBlend θ A B x⟩ : TangentBundle I M)) O :=
  ((contMDiffOn_const.sub hθ).smul_section hA).add_section (hθ.smul_section hB)

omit [IsManifold I ∞ M] in
private theorem birthFieldBlend_descends {θ : M → ℝ} {f : M → ℝ}
    {A B : (x : M) → TangentSpace I x} {x : M} (hθ : θ x ∈ Icc 0 1)
    (hA : θ x < 1 → dfV I f A x < 0) (hB : 0 < θ x → dfV I f B x < 0) :
    dfV I f (birthFieldBlend θ A B) x < 0 := by
  rw [← dfL_apply]
  simp only [birthFieldBlend, map_add, map_smul, smul_eq_mul, dfL_apply]
  rcases hθ.1.eq_or_lt with ht | ht
  · simp [← ht, hA (by linarith)]
  rcases hθ.2.eq_or_lt with hu | hu
  · simp [hu, hB ht]
  exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hu) (hA hu))
    (mul_neg_of_pos_of_neg ht (hB ht))

end Blend

section Native

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞} {a h₀ b : ℝ}

/-- The exact born height equipped with a supported descending field and its
two normalized charts. The open set controls where the field is changed. -/
structure NativeBirthField (B : NativeBirthHeight S e a h₀ b) (O : Set (W U)) where
  K : Set (W U)
  compact : IsCompact K
  contains_height_support : e '' B.localBirth.K ⊆ K
  support_in : K ⊆ O
  interior_support : K ⊆ interior Z.carrier \ closure D.N
  V : (x : W U) → TangentSpace fiveModel x
  smooth : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,E5)) ∞
    (fun x => (⟨x,V x⟩ : TangentBundle fiveModel (W U)))
  germ_off : ∀ x ∉ K, (fun z => (⟨z,V z⟩ : TangentBundle fiveModel (W U))) =ᶠ[𝓝 x]
    (fun z => (⟨z,S.V z⟩ : TangentBundle fiveModel (W U)))
  eq_off : ∀ x ∉ K, V x = S.V x
  negative : ∀ x ∈ Z.carrier, ¬ IsCriticalPointAt nativeModel B.f x → dfV fiveModel B.f V x < 0
  low : MorseNormalChart fiveModel B.f (e (axis B.localBirth.r))
  high : MorseNormalChart fiveModel B.f (e (axis (-B.localBirth.r)))
  low_index : low.k = 2
  high_index : high.k = 3
  low_in : low.χ '' ball 0 low.R' ⊆ K
  high_in : high.χ '' ball 0 high.R' ⊆ K
  disjoint : Disjoint (low.χ '' ball 0 low.R') (high.χ '' ball 0 high.R')
  low_model : ∀ y, ‖y‖ < low.r₀ →
    mfderiv fiveModel 𝓘(ℝ,E5) low.χ.symm (low.χ y) (V (low.χ y)) =
      ModelField.modelField low.k low.r₀ y
  high_model : ∀ y, ‖y‖ < high.r₀ →
    mfderiv fiveModel 𝓘(ℝ,E5) high.χ.symm (high.χ y) (V (high.χ y)) =
      ModelField.modelField high.k high.r₀ y

/-- Construct the field on the same birth witness. All later changes to the
old field lie in a compact subset of the admitted part of that birth chart. -/
theorem exists_native_birth_field_in (B : NativeBirthHeight S e a h₀ b)
    (O : Set (W U)) (hO : IsOpen O) (hKO : e '' B.localBirth.K ⊆ O)
    (hOΩ : O ⊆ e '' ball (0 : E5) B.δ) : Nonempty (NativeBirthField B O) := by
  classical
  let Ω := e '' ball (0 : E5) B.δ
  let p := e (axis B.localBirth.r)
  let q := e (axis (-B.localBirth.r))
  let e₅ := e.trans (modelChange U).toPartialDiffeomorph
  have he₅src : e.source ⊆ e₅.source := fun _ h => ⟨h, mem_univ _⟩
  have hΩtarget : Ω ⊆ e₅.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact e₅.map_source (he₅src (B.ball_source hy))
  have hΩcut : Ω ⊆ interior Z.carrier \ closure D.N := B.ball_inside
  have hΩcarrier : Ω ⊆ Z.carrier := fun _ hx => interior_subset (hΩcut hx).1
  let A := ball (0 : E5) B.δ ∩ (e.source ∩ e ⁻¹' O)
  have hA : IsOpen A := isOpen_ball.inter (e.toOpenPartialHomeomorph.isOpen_inter_preimage hO)
  have hLA : B.localBirth.K ⊆ A := by
    intro y hy
    exact ⟨B.localBirth.inside hy, B.ball_source (B.localBirth.inside hy), hKO (mem_image_of_mem e hy)⟩
  obtain ⟨Q₀, hQ₀, hLQ₀, hQ₀A⟩ := exists_compact_between B.localBirth.compact hA hLA
  obtain ⟨Q₁, hQ₁, hQ₀Q₁, hQ₁A⟩ := exists_compact_between hQ₀ hA hQ₀A
  have hQ₀Q₁' : Q₀ ⊆ Q₁ := hQ₀Q₁.trans interior_subset
  let K := e '' Q₁
  have hK : IsCompact K := hQ₁.image_of_continuousOn (e.contMDiffOn.continuousOn.mono
    fun _ hy => (hQ₁A hy).2.1)
  have hKin : K ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hQ₁A hy).2.2
  let H := e '' interior Q₀
  have hH : IsOpen H := e.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior
    (fun _ hy => (hQ₀A (interior_subset hy)).2.1)
  have hHK : H ⊆ K := image_mono (interior_subset.trans hQ₀Q₁')
  have hKheight : e '' B.localBirth.K ⊆ H := image_mono hLQ₀
  have hpH : p ∈ H := hKheight B.low_in_support
  have hqH : q ∈ H := hKheight B.high_in_support
  have hpΩ : p ∈ Ω := hOΩ (hKin (hHK hpH))
  have hqΩ : q ∈ Ω := hOΩ (hKin (hHK hqH))
  have hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ B.f :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I := nativeModel) fiveCoordinates).mpr B.smooth
  have hcrit (x : W U) (hx : x = p ∨ x = q) :
      x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel B.f x := by
    change x ∈ {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel B.f x}
    rw [B.critical_exact]
    exact Or.inr hx
  have hInt (x : W U) (hx : x ∈ Ω) : nativeModel.IsInteriorPoint x := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ((e.isLocalDiffeomorphAt _ _ _ (B.ball_source hy)).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
  have hInt₅ (x : W U) (hx : x ∈ Ω) : fiveModel.IsInteriorPoint x :=
    (((modelChange U).isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).mp (hInt x hx)
  have hND₅ (x : W U) (hx : x ∈ Ω) (hc : x = p ∨ x = q) :
      IsNondegenerateCriticalPointAt fiveModel B.f x :=
    (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
      nativeModel fiveCoordinates B.smooth (hInt x hx)).mpr
        (B.nondegenerate x (hcrit x hc).1 (hcrit x hc).2)
  have hIdx (x : W U) (hx : x ∈ Ω) (hc : x = p ∨ x = q) :
      morseIndex fiveModel B.f x = morseIndex nativeModel B.f x :=
    DifferentialGeometry.Morse.sigNeg_chartHessianAt_transContinuousLinearEquiv
      nativeModel fiveCoordinates B.smooth (hInt x hx) (hcrit x hc).2
  obtain ⟨Np, Nq, hNp, hNq, hpN, hqN, hN⟩ := t2_separation B.distinct
  obtain ⟨dp, hdp, hpChart, hpSize⟩ := exists_birth_normal_chart hg (hInt₅ p hpΩ)
    (hND₅ p hpΩ (Or.inl rfl)) (by decide : 2 ≤ 5)
    ((hIdx p hpΩ (Or.inl rfl)).trans B.low_index) (H ∩ Np) (hH.inter hNp) ⟨hpH,hpN⟩
  obtain ⟨dq, hdq, hqChart, hqSize⟩ := exists_birth_normal_chart hg (hInt₅ q hqΩ)
    (hND₅ q hqΩ (Or.inr rfl)) (by decide : 3 ≤ 5)
    ((hIdx q hqΩ (Or.inr rfl)).trans B.high_index) (H ∩ Nq) (hH.inter hNq) ⟨hqH,hqN⟩
  have hDis : Disjoint (dp.χ '' ball 0 dp.R') (dq.χ '' ball 0 dq.R') :=
    hN.mono (hpChart.trans inter_subset_right) (hqChart.trans inter_subset_right)
  obtain ⟨κ, hκ0, hκ1, hκ01⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ,E5)
    (n := ⊤) isOpen_interior.isClosed_compl hQ₀.isClosed
    (disjoint_compl_left_iff_subset.2 hQ₀Q₁)
  let θ : W U → ℝ := fun x => κ (e₅.symm x)
  have hθ01 : ∀ x, θ x ∈ Icc 0 1 := fun x => hκ01 (e₅.symm x)
  have hθ0 (x : W U) (hx : x ∈ e₅.target) (hxK : x ∉ K) : θ x = 0 := by
    apply hκ0
    intro h
    apply hxK
    exact ⟨e₅.symm x, interior_subset h, e₅.right_inv hx⟩
  have hθ1 (x : W U) (hx : x ∈ H) : θ x = 1 := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hs := he₅src ((hQ₀A (interior_subset hy)).2.1)
    exact (congrArg κ (e₅.left_inv hs)).trans (hκ1 (interior_subset hy))
  have hθ : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ θ e₅.target :=
    κ.contMDiff.comp_contMDiffOn e₅.symm.contMDiffOn
  let G := birthChartPush e₅ (birthNegativeGradient B.localBirth.h)
  let bp := dp.pushFun dp.bumpY
  let bq := dq.pushFun dq.bumpY
  let Mp := dp.push dp.modelY
  let Mq := dq.push dq.modelY
  let F := birthFieldBlend bq (birthFieldBlend bp G Mp) Mq
  let V : (x : W U) → TangentSpace fiveModel x := fun x =>
    if x ∈ e₅.target then birthFieldBlend θ S.V F x else S.V x
  have hraw : ContMDiffOn fiveModel (fiveModel.prod 𝓘(ℝ,E5)) ∞
      (fun x => (⟨x,birthFieldBlend θ S.V F x⟩ : TangentBundle fiveModel (W U))) e₅.target :=
    contMDiffOn_birthFieldBlend hθ S.V_smooth.contMDiffOn
      (contMDiffOn_birthFieldBlend dq.contMDiff_pushFun_bumpY.contMDiffOn
        (contMDiffOn_birthFieldBlend dp.contMDiff_pushFun_bumpY.contMDiffOn
          (contMDiffOn_birthChartPush e₅ (contDiff_birthNegativeGradient B.localBirth.smooth))
          dp.contMDiff_push_modelY.contMDiffOn) dq.contMDiff_push_modelY.contMDiffOn)
  have hVoff (x : W U) (hx : x ∉ K) : V x = S.V x := by
    by_cases ht : x ∈ e₅.target
    · simp [V, ht, birthFieldBlend, hθ0 x ht hx]
    · simp [V, ht]
  have hVgerm (x : W U) (hx : x ∉ K) :
      (fun z => (⟨z,V z⟩ : TangentBundle fiveModel (W U))) =ᶠ[𝓝 x]
        (fun z => (⟨z,S.V z⟩ : TangentBundle fiveModel (W U))) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with z hz
    rw [hVoff z hz]
  have hV : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,E5)) ∞
      (fun x => (⟨x,V x⟩ : TangentBundle fiveModel (W U))) := by
    intro x
    by_cases hx : x ∈ e₅.target
    · refine (hraw.contMDiffAt (e₅.open_target.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [e₅.open_target.mem_nhds hx] with z hz
      simp [V, hz]
    · exact (S.V_smooth x).congr_of_eventuallyEq
        (hVgerm x (fun h => hx (hΩtarget (hOΩ (hKin h)))))
  have hGneg (x : W U) (hx : x ∈ Ω) (hc : ¬ IsCriticalPointAt nativeModel B.f x) :
      dfV fiveModel B.f G x < 0 := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hloc : B.f ∘ e =ᶠ[𝓝 y] (fun z => B.localBirth.h z + h₀) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz => (B.on_chart z hz).trans (add_comm _ _)
    have hd : fderiv ℝ (B.f ∘ e) y = fderiv ℝ B.localBirth.h y :=
      hloc.fderiv_eq.trans (fderiv_add_const h₀)
    have hn : fderiv ℝ B.localBirth.h y ≠ 0 := by
      intro hz
      exact hc ((nativeBirthChart_critical_data e B.smooth (B.ball_source hy)).1.mpr (hd.trans hz))
    change dfV fiveModel B.f G (e₅ y) < 0
    rw [show dfV fiveModel B.f G (e₅ y) =
      fderiv ℝ (B.f ∘ e₅) y (birthNegativeGradient B.localBirth.h y) from
        dfV_birthChartPush e₅ _ hg (he₅src (B.ball_source hy))]
    change fderiv ℝ (B.f ∘ e) y (birthNegativeGradient B.localBirth.h y) < 0
    rw [hd]
    exact birthNegativeGradient_descends hn
  have hmodelNeg {z : W U} (d : MorseNormalChart fiveModel B.f z)
      (hcz : IsCriticalPointAt nativeModel B.f z) {x : W U}
      (hc : ¬ IsCriticalPointAt nativeModel B.f x) (hpos : 0 < d.pushFun d.bumpY x) :
      dfV fiveModel B.f (d.push d.modelY) x < 0 := by
    obtain ⟨y, hy, rfl⟩ := d.mem_of_pushFun_bumpY_ne_zero hpos.ne'
    exact d.dfV_push_modelY_neg hg hy (fun he => hc (by rwa [he, d.hχ0]))
  have hpCrit := (hcrit p (Or.inl rfl)).2
  have hqCrit := (hcrit q (Or.inr rfl)).2
  have hFneg (x : W U) (hx : x ∈ Ω) (hc : ¬ IsCriticalPointAt nativeModel B.f x) :
      dfV fiveModel B.f F x < 0 :=
    birthFieldBlend_descends ⟨dq.pushFun_bumpY_nonneg x, dq.pushFun_bumpY_le_one x⟩
      (fun _ => birthFieldBlend_descends ⟨dp.pushFun_bumpY_nonneg x, dp.pushFun_bumpY_le_one x⟩
        (fun _ => hGneg x hx hc) (hmodelNeg dp hpCrit hc))
      (hmodelNeg dq hqCrit hc)
  have hOld (x : W U) (hx : x ∈ Z.carrier) (hc : ¬ IsCriticalPointAt nativeModel B.f x)
      (hk : x ∉ e '' B.localBirth.K) : dfV fiveModel B.f S.V x < 0 := by
    have he := B.germ_off x hk
    have hcritOld : ¬ IsCriticalPointAt nativeModel S.f x :=
      fun hh => hc ((MonotoneShift.isCriticalPointAt_congr_nhds he).mpr hh)
    have hder := he.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ))
    have hval := he.eq_of_nhds
    unfold dfV
    rw [hder]
    exact S.negative x hx hcritOld
  have hneg (x : W U) (hx : x ∈ Z.carrier) (hc : ¬ IsCriticalPointAt nativeModel B.f x) :
      dfV fiveModel B.f V x < 0 := by
    by_cases hk : x ∈ K
    · have hxΩ := hOΩ (hKin hk)
      have hxt := hΩtarget hxΩ
      have hpoint : V x = birthFieldBlend θ S.V F x := by simp [V, hxt]
      have h := birthFieldBlend_descends (hθ01 x)
        (fun ht => hOld x hx hc (fun hh => ht.ne (hθ1 x (hKheight hh))))
        (fun _ => hFneg x hxΩ hc)
      simpa only [dfV, hpoint] using h
    · have h := hOld x hx hc (fun hh => hk (hHK (hKheight hh)))
      simpa only [dfV, hVoff x hk] using h
  have hmodp (y : E5) (hy : ‖y‖ < dp.r₀) :
      mfderiv fiveModel 𝓘(ℝ,E5) dp.χ.symm (dp.χ y) (V (dp.χ y)) =
        ModelField.modelField dp.k dp.r₀ y := by
    have hsmall := hpSize y hy
    have hyb : y ∈ ball (0 : E5) dp.R' := dp.mem_ball_of_le (by linarith [dp.R_pos])
    have hx := mem_image_of_mem dp.χ hyb
    have hxH := (hpChart hx).1
    have hzero : bq (dp.χ y) = 0 := by
      by_contra hn
      exact Set.disjoint_left.mp hDis hx (dq.mem_image_ball_of_pushFun_bumpY_ne_zero hn)
    have hv : V (dp.χ y) = Mp (dp.χ y) := by
      simp [V, hΩtarget (hOΩ (hKin (hHK hxH))), birthFieldBlend, hθ1 _ hxH, F, bp,
        dp.pushFun_bumpY_chart_eq_one hsmall.le, hzero]
    rw [hv]
    exact dp.pullback_push_modelY (by linarith [dp.R_pos])
  have hmodq (y : E5) (hy : ‖y‖ < dq.r₀) :
      mfderiv fiveModel 𝓘(ℝ,E5) dq.χ.symm (dq.χ y) (V (dq.χ y)) =
        ModelField.modelField dq.k dq.r₀ y := by
    have hsmall := hqSize y hy
    have hyb : y ∈ ball (0 : E5) dq.R' := dq.mem_ball_of_le (by linarith [dq.R_pos])
    have hxH := (hqChart (mem_image_of_mem dq.χ hyb)).1
    have hv : V (dq.χ y) = Mq (dq.χ y) := by
      simp [V, hΩtarget (hOΩ (hKin (hHK hxH))), birthFieldBlend, hθ1 _ hxH, F, bq,
        dq.pushFun_bumpY_chart_eq_one hsmall.le]
    rw [hv]
    exact dq.pullback_push_modelY (by linarith [dq.R_pos])
  exact ⟨{
    K := K
    compact := hK
    contains_height_support := hKheight.trans hHK
    support_in := hKin
    interior_support := hKin.trans (hOΩ.trans hΩcut)
    V := V
    smooth := hV
    germ_off := hVgerm
    eq_off := hVoff
    negative := hneg
    low := dp
    high := dq
    low_index := hdp
    high_index := hdq
    low_in := fun _ hx => hHK (hpChart hx).1
    high_in := fun _ hx => hHK (hqChart hx).1
    disjoint := hDis
    low_model := hmodp
    high_model := hmodq }⟩

/-- The field and normalized charts for any exact selected birth witness. -/
theorem exists_native_birth_field (B : NativeBirthHeight S e a h₀ b) :
    Nonempty (NativeBirthField B (e '' ball (0 : E5) B.δ)) :=
  exists_native_birth_field_in B _ (e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    isOpen_ball B.ball_source) (image_mono B.localBirth.inside) (Subset.rfl)

end Native
end Poincare4D.B2S
