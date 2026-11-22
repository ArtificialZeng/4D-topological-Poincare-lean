import H2NBallCollars
import H2JNativeFlow
import H2KMarkSubmersion

/-! T2 (collar engine): 4D manifold-with-boundary atlas (`FaceLocalChart`) mirroring `E1AAtlas`,
ambient smoothness criteria for `ShellLocalChart`/`FaceLocalChart`, smooth flow tubes,
and `collaredFace_of_flow` turning any transverse complete ambient flow into a `CollaredFace`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K DifferentialGeometry.Topology
open DifferentialGeometry.Manifold.RegularLevel DifferentialGeometry.Manifold.RegularZero
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Ambient smoothness criterion into a `CorneredPiece` built from `ShellLocalChart`s. -/
theorem shell_contMDiffAt_of_ambient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {S C : Set (W U)} (D : ∀ x : S, ShellLocalChart C x)
    {f : M → S} {m : M} (hc : ContinuousAt f m)
    (hf : ContMDiffAt I nativeModel ∞ (fun x => (f x).val) m) :
    letI := shellChartedSpace D
    ContMDiffAt I triadModel ∞ f m := by
  letI := shellChartedSpace D
  letI : IsManifold triadModel ∞ S := shellIsManifold D
  rw [contMDiffAt_iff_target]
  refine ⟨hc,?_⟩
  let A := D (f m)
  have hfwd : ContMDiffAt nativeModel 𝓘(ℝ,Euclidean4 × EuclideanSpace ℝ (Fin 1)) ∞ A.forward (f m).val :=
    A.forward_smooth.contMDiffAt (A.domain.isOpen.mem_nhds (A.source_in (f m) A.center))
  refine (hfwd.comp m hf).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (A.chart.open_source.mem_nhds A.center)] with y hy
  exact (A.forward_eq (f y) hy).symm

/-- 4D manifold-with-boundary chart on a face `F ⊆ W U` extending smoothly to an ambient open set. -/
structure FaceLocalChart (F : Set (W U)) (x : F) where
  chart : OpenPartialHomeomorph F (EuclideanHalfSpace 4)
  center : x ∈ chart.source
  domain : Opens (W U)
  forward : W U → Euclidean4
  forward_smooth : ContMDiffOn nativeModel 𝓘(ℝ,Euclidean4) ∞ forward domain
  source_in : ∀ y ∈ chart.source, y.val ∈ domain
  forward_eq : ∀ y ∈ chart.source, forward y.val = (𝓡∂ 4) (chart y)
  inverse_smooth : ContMDiffOn (𝓡∂ 4) nativeModel ∞ (fun z => (chart.symm z).val) chart.target

theorem FaceLocalChart.transition {F : Set (W U)} {x y : F}
    (A : FaceLocalChart F x) (B : FaceLocalChart F y) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (A.chart.symm.trans B.chart) (A.chart.symm.trans B.chart).source := by
  have hinv : ContMDiffOn (𝓡∂ 4) nativeModel ∞ (fun z => (A.chart.symm z).val)
      (A.chart.symm.trans B.chart).source := A.inverse_smooth.mono inter_subset_left
  have hcomp := B.forward_smooth.comp hinv (fun z hz => B.source_in (A.chart.symm z) hz.2)
  have hr : MapsTo (B.forward ∘ fun z => (A.chart.symm z).val)
      (A.chart.symm.trans B.chart).source (range (𝓡∂ 4)) := by
    intro z hz; change B.forward (A.chart.symm z).val ∈ range (𝓡∂ 4)
    rw [B.forward_eq (A.chart.symm z) hz.2]; exact mem_range_self _
  apply ((𝓡∂ 4).contMDiffOn_symm.comp hcomp hr).congr
  intro z hz
  change B.chart (A.chart.symm z) = (𝓡∂ 4).symm (B.forward (A.chart.symm z).val)
  rw [B.forward_eq (A.chart.symm z) hz.2]; exact ((𝓡∂ 4).left_inv _).symm

@[reducible] def faceChartedSpace {F : Set (W U)} (D : ∀ x : F, FaceLocalChart F x) :
    ChartedSpace (EuclideanHalfSpace 4) F where
  atlas := range fun x => (D x).chart
  chartAt x := (D x).chart
  mem_chart_source x := (D x).center
  chart_mem_atlas x := mem_range_self x

theorem faceIsManifold {F : Set (W U)} (D : ∀ x : F, FaceLocalChart F x) :
    letI := faceChartedSpace D
    IsManifold (𝓡∂ 4) ∞ F := by
  letI := faceChartedSpace D
  apply isManifold_of_contDiffOn (𝓡∂ 4) ∞ F
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  exact contDiffOn_of_contMDiffOn_modelSpace (𝓡∂ 4) ((D x).transition (D y))

theorem faceInclusionSmooth {F : Set (W U)} (D : ∀ x : F, FaceLocalChart F x) :
    letI := faceChartedSpace D
    ContMDiff (𝓡∂ 4) nativeModel ∞ (Subtype.val : F → W U) := by
  letI := faceChartedSpace D
  letI : IsManifold (𝓡∂ 4) ∞ F := faceIsManifold D
  intro x
  have he : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (D x).chart x :=
    contMDiffOn_chart.contMDiffAt ((D x).chart.open_source.mem_nhds (D x).center)
  have hi := (D x).inverse_smooth.contMDiffAt
    ((D x).chart.open_target.mem_nhds ((D x).chart.map_source (D x).center))
  apply (hi.comp x he).congr_of_eventuallyEq
  filter_upwards [(D x).chart.open_source.mem_nhds (D x).center] with y hy
  exact congrArg Subtype.val ((D x).chart.left_inv hy).symm

theorem face_contMDiffAt_of_ambient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Set (W U)} (D : ∀ x : F, FaceLocalChart F x)
    {f : M → F} {m : M} (hc : ContinuousAt f m)
    (hf : ContMDiffAt I nativeModel ∞ (fun x => (f x).val) m) :
    letI := faceChartedSpace D
    ContMDiffAt I (𝓡∂ 4) ∞ f m := by
  letI := faceChartedSpace D
  letI : IsManifold (𝓡∂ 4) ∞ F := faceIsManifold D
  rw [contMDiffAt_iff_target]
  refine ⟨hc,?_⟩
  let A := D (f m)
  have hfwd : ContMDiffAt nativeModel 𝓘(ℝ,Euclidean4) ∞ A.forward (f m).val :=
    A.forward_smooth.contMDiffAt (A.domain.isOpen.mem_nhds (A.source_in (f m) A.center))
  refine (hfwd.comp m hf).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (A.chart.open_source.mem_nhds A.center)] with y hy
  exact (A.forward_eq (f y) hy).symm

/-- Build a `FaceLocalChart` from an indoor `PartialDiffeomorph` cutting `F` as `{z.1 0 ≥ 0, z.2 0 = 0}`. -/
def faceLocalChart_of_diffeo {F : Set (W U)} (x : F)
    (Φ : PartialDiffeomorph shellEuclidean shellEuclidean ShellE ShellE ∞)
    (hx : extChartAt nativeModel x.val x.val ∈ Φ.source)
    (hsrc : Φ.source ⊆ (extChartAt nativeModel x.val).target)
    (hF : ∀ z ∈ Φ.source, (extChartAt nativeModel x.val).symm z ∈ F ↔
      0 ≤ (Φ z).1 0 ∧ (Φ z).2 0 = 0) :
    FaceLocalChart F x := by
  classical
  let e := extChartAt nativeModel x.val
  let dom : Set (W U) := e.source ∩ e ⁻¹' Φ.source
  have hdom : IsOpen dom := (continuousOn_extChartAt x.val).isOpen_inter_preimage (isOpen_extChartAt_source x.val) Φ.open_source
  have hxdom : x.val ∈ dom := ⟨mem_extChartAt_source x.val,hx⟩
  let emb : EuclideanHalfSpace 4 → ShellE := fun w => ((𝓡∂ 4) w,(0 : EuclideanSpace ℝ (Fin 1)))
  have hemb_cont : Continuous emb := (𝓡∂ 4).continuous.prodMk continuous_const
  let tgt : Set (EuclideanHalfSpace 4) := emb ⁻¹' Φ.target
  have htgt : IsOpen tgt := Φ.open_target.preimage hemb_cont
  let FΦ := Φ.toOpenPartialHomeomorph
  have hF_dom (y : F) (hy : y.val ∈ dom) : 0 ≤ (Φ (e y.val)).1 0 ∧ (Φ (e y.val)).2 0 = 0 := by
    have h := (hF (e y.val) hy.2).1; rw [e.left_inv hy.1] at h; exact h y.property
  have hinv_mem (w : EuclideanHalfSpace 4) (hw : w ∈ tgt) : e.symm (FΦ.symm (emb w)) ∈ F := by
    have h1 := FΦ.map_target hw
    apply (hF _ h1).2
    change 0 ≤ (FΦ (FΦ.symm (emb w))).1 0 ∧ (FΦ (FΦ.symm (emb w))).2 0 = 0
    rw [FΦ.right_inv hw]; exact ⟨w.property,rfl⟩
  let c : OpenPartialHomeomorph F (EuclideanHalfSpace 4) :=
    { toFun := fun y => (𝓡∂ 4).symm (FΦ (e y.val)).1
      invFun := fun w => if h : w ∈ tgt then ⟨e.symm (FΦ.symm (emb w)),hinv_mem w h⟩ else x
      source := Subtype.val ⁻¹' dom
      target := tgt
      map_source' := fun y hy => by
        have h1 := hF_dom y hy
        have h2 : emb ((𝓡∂ 4).symm (FΦ (e y.val)).1) = FΦ (e y.val) := by
          apply Prod.ext
          · exact (𝓡∂ 4).right_inv ⟨⟨(FΦ (e y.val)).1,h1.1⟩,rfl⟩
          · ext i; fin_cases i; exact h1.2.symm
        change emb ((𝓡∂ 4).symm (FΦ (e y.val)).1) ∈ FΦ.target
        rw [h2]; exact FΦ.map_source hy.2
      map_target' := fun w hw => by
        change (if h : w ∈ tgt then ⟨e.symm (FΦ.symm (emb w)),hinv_mem w h⟩ else x).val ∈ dom
        rw [dite_eq_left hw]
        have h1 := FΦ.map_target hw
        have h2 := hsrc h1
        exact ⟨e.map_target h2,by change e (e.symm (FΦ.symm (emb w))) ∈ FΦ.source; rw [e.right_inv h2]; exact h1⟩
      left_inv' := fun y hy => by
        have h1 := hF_dom y hy
        have h2 : emb ((𝓡∂ 4).symm (FΦ (e y.val)).1) = FΦ (e y.val) := by
          apply Prod.ext
          · exact (𝓡∂ 4).right_inv ⟨⟨(FΦ (e y.val)).1,h1.1⟩,rfl⟩
          · ext i; fin_cases i; exact h1.2.symm
        have ht : (𝓡∂ 4).symm (FΦ (e y.val)).1 ∈ tgt := by change emb _ ∈ FΦ.target; rw [h2]; exact FΦ.map_source hy.2
        apply Subtype.ext
        change (if h : (𝓡∂ 4).symm (FΦ (e y.val)).1 ∈ tgt then _ else x).val = y.val
        rw [dite_eq_left ht]; change e.symm (FΦ.symm (emb _)) = y.val
        rw [h2,FΦ.left_inv hy.2,e.left_inv hy.1]
      right_inv' := fun w hw => by
        change (𝓡∂ 4).symm (FΦ (e (if h : w ∈ tgt then _ else x).val)).1 = w
        rw [dite_eq_left hw]
        have h1 := FΦ.map_target hw
        change (𝓡∂ 4).symm (FΦ (e (e.symm (FΦ.symm (emb w))))).1 = w
        rw [e.right_inv (hsrc h1),FΦ.right_inv hw]; exact (𝓡∂ 4).left_inv w
      open_source := hdom.preimage continuous_subtype_val
      open_target := htgt
      continuousOn_toFun := by
        have h1 : ContinuousOn (fun y : F => (FΦ (e y.val)).1) (Subtype.val ⁻¹' dom) :=
          continuous_fst.comp_continuousOn (FΦ.continuousOn.comp
            ((continuousOn_extChartAt x.val).comp continuous_subtype_val.continuousOn (fun _ hy => hy.1))
            (fun _ hy => hy.2))
        exact (𝓡∂ 4).continuous_symm.comp_continuousOn h1
      continuousOn_invFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        have h1 : ContinuousOn (fun w : EuclideanHalfSpace 4 => e.symm (FΦ.symm (emb w))) tgt :=
          (continuousOn_extChartAt_symm x.val).comp (FΦ.continuousOn_symm.comp hemb_cont.continuousOn (fun _ hw => hw))
            (fun _ hw => hsrc (FΦ.map_target hw))
        exact h1.congr fun w hw => by change (if h : w ∈ tgt then _ else x).val = _; rw [dite_eq_left hw] }
  have he_sm : ContMDiffOn nativeModel shellEuclidean ∞ e e.source := by
    change ContMDiffOn nativeModel shellEuclidean ∞ (extChartAt nativeModel x.val) (extChartAt nativeModel x.val).source
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  have hfwd_sm : ContMDiffOn nativeModel 𝓘(ℝ,Euclidean4) ∞ (fun p => (FΦ (e p)).1) dom :=
    (ContinuousLinearMap.fst ℝ Euclidean4 (EuclideanSpace ℝ (Fin 1))).contDiff.contMDiff.comp_contMDiffOn
      (Φ.contMDiffOn.comp (he_sm.mono inter_subset_left) (fun _ hy => hy.2))
  have hinv_sm : ContMDiffOn (𝓡∂ 4) nativeModel ∞ (fun w => (c.symm w).val) tgt := by
    have hemb_sm : ContMDiff (𝓡∂ 4) shellEuclidean ∞ emb :=
      (ContinuousLinearMap.inl ℝ Euclidean4 (EuclideanSpace ℝ (Fin 1))).contDiff.contMDiff.comp (𝓡∂ 4).contMDiff
    have h1 : ContMDiffOn (𝓡∂ 4) nativeModel ∞ (fun w => e.symm (FΦ.symm (emb w))) tgt :=
      (contMDiffOn_extChartAt_symm x.val).comp (Φ.symm.contMDiffOn.comp hemb_sm.contMDiffOn (fun _ hw => hw))
        (fun _ hw => hsrc (FΦ.map_target hw))
    exact h1.congr fun w hw => by change (if h : w ∈ tgt then _ else x).val = _; rw [dite_eq_left hw]
  exact ⟨c,hxdom,⟨dom,hdom⟩,fun p => (FΦ (e p)).1,hfwd_sm,fun _ hy => hy,
    fun y hy => ((𝓡∂ 4).right_inv ⟨⟨(FΦ (e y.val)).1,(hF_dom y hy).1⟩,rfl⟩).symm,hinv_sm⟩

/-- Swap coordinate `0` of `Euclidean4` with coordinate `0` of `EuclideanSpace ℝ (Fin 1)`. -/
private def swapShellCoord0 : ShellE ≃L[ℝ] ShellE :=
  { toFun := fun z => (toLp 2 (fun i : Fin 4 => if i = 0 then z.2 0 else z.1 i),toLp 2 (fun _ => z.1 0))
    invFun := fun z => (toLp 2 (fun i : Fin 4 => if i = 0 then z.2 0 else z.1 i),toLp 2 (fun _ => z.1 0))
    left_inv := fun z => Prod.ext (by ext i; by_cases hi : i = 0 <;> simp [hi]) (by ext i; fin_cases i; simp)
    right_inv := fun z => Prod.ext (by ext i; by_cases hi : i = 0 <;> simp [hi]) (by ext i; fin_cases i; simp)
    map_add' := fun x y => Prod.ext (by ext i; by_cases hi : i = 0 <;> simp [hi]) (by ext i; fin_cases i; simp)
    map_smul' := fun r x => Prod.ext (by ext i; by_cases hi : i = 0 <;> simp [hi]) (by ext i; fin_cases i; simp)
    continuous_toFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      by_cases hi : i = 0
      · simp only [hi,ite_true]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd
      · simp only [hi,ite_false]; exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst)).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_fst))
    continuous_invFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      by_cases hi : i = 0
      · simp only [hi,ite_true]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd
      · simp only [hi,ite_false]; exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst)).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_fst)) }

theorem faceLocalChart_of_scalar {F : Set (W U)} (x : F) (hb : x.val ∉ cylinderBoundary U)
    (f : W U → ℝ) (hf : ∀ᶠ y in 𝓝 x.val, ContMDiffAt nativeModel 𝓘(ℝ) ∞ f y)
    (hr : Surjective (mfderiv nativeModel 𝓘(ℝ) f x.val))
    (hF : ∀ᶠ y in 𝓝 x.val, y ∈ F ↔ f y = 0) :
    Nonempty (FaceLocalChart F x) := by
  let e := extChartAt nativeModel x.val
  obtain ⟨V,hV,hread⟩ := mark_chart_neighborhood hb (inter_mem hf hF)
  have hFsm : ContDiffOn ℝ ∞ (f ∘ e.symm) V := contMDiffOn_iff_contDiffOn.mp
    ((show ContMDiffOn nativeModel _ ∞ f {y | ContMDiffAt nativeModel _ ∞ f y} from fun _ hy => hy.contMDiffWithinAt).comp
      ((contMDiffOn_extChartAt_symm _).mono fun z hz => (hread z hz).1) (fun z hz => (hread z hz).2.1))
  have hrf : Surjective (fderiv ℝ (f ∘ e.symm) (e x.val)) := by
    rw [mark_chart_derivative x.val ((hFsm.contDiffAt (V.isOpen.mem_nhds hV)).differentiableAt (by simp))]; exact hr
  obtain ⟨Φ0,hz,hsub,hΦ⟩ := e1a_scalar_coordinates V.isOpen hV hFsm hrf (ContinuousLinearEquiv.refl ℝ ℝ)
  let Φ := Φ0.trans (sliceAffine swapShellCoord0 (0 : ShellE)).toPartialDiffeomorph
  refine ⟨faceLocalChart_of_diffeo x Φ ⟨hz,mem_univ _⟩ (fun _ h => (hread _ (hsub h.1)).1) fun z hz' => ?_⟩
  have h1 := (hΦ z hz'.1).1; have h2 := (hΦ z hz'.1).2
  have hs1 : (Φ z).1 0 = (Φ0 z).2 0 := by change (swapShellCoord0 (Φ0 z) + 0).1 0 = _; simp [swapShellCoord0]
  have hs2 : (Φ z).2 0 = (Φ0 z).1 0 := by change (swapShellCoord0 (Φ0 z) + 0).2 0 = _; simp [swapShellCoord0]
  rw [hs1,hs2,h1,and_iff_right h2.le]; exact (hread z (hsub hz'.1)).2.2

theorem faceLocalChart_of_pair {F : Set (W U)} (x : F) (hb : x.val ∉ cylinderBoundary U)
    (f : W U → ℝ × ℝ) (hf : ∀ᶠ y in 𝓝 x.val, ContMDiffAt nativeModel 𝓘(ℝ,ℝ × ℝ) ∞ f y)
    (hr : Surjective (mfderiv nativeModel 𝓘(ℝ,ℝ × ℝ) f x.val))
    (hF : ∀ᶠ y in 𝓝 x.val, y ∈ F ↔ 0 ≤ (f y).1 ∧ (f y).2 = 0) :
    Nonempty (FaceLocalChart F x) := by
  let e := extChartAt nativeModel x.val
  obtain ⟨V,hV,hread⟩ := mark_chart_neighborhood hb (inter_mem hf hF)
  have hFsm : ContDiffOn ℝ ∞ (f ∘ e.symm) V := contMDiffOn_iff_contDiffOn.mp
    ((show ContMDiffOn nativeModel _ ∞ f {y | ContMDiffAt nativeModel _ ∞ f y} from fun _ hy => hy.contMDiffWithinAt).comp
      ((contMDiffOn_extChartAt_symm _).mono fun z hz => (hread z hz).1) (fun z hz => (hread z hz).2.1))
  have hrf : Surjective (fderiv ℝ (f ∘ e.symm) (e x.val)) := by
    rw [mark_chart_derivative x.val ((hFsm.contDiffAt (V.isOpen.mem_nhds hV)).differentiableAt (by simp))]; exact hr
  obtain ⟨Φ,hz,hsub,hΦ⟩ := mark_pair_coordinates V.isOpen hV hFsm hrf
  refine ⟨faceLocalChart_of_diffeo x Φ hz (fun _ h => (hread _ (hsub h)).1) fun z hz' => ?_⟩
  rw [(hΦ z hz').1,(hΦ z hz').2]; exact (hread z (hsub hz')).2.2

/-- Smooth flow tube around any compact `K ⊆ R` (open): `F.flow` is `ContMDiffOn` on `Ioo (-δ) δ ×ˢ G`
and maps `Icc (-δ) δ ×ˢ G` into `R`. -/
theorem nativeFlowFamily_smooth_tube {V : NativeField U} (F : NativeFlowFamily V)
    {K R : Set (W U)} (hK : IsCompact K) (hR : IsOpen R) (hKR : K ⊆ R) :
    ∃ δ > (0 : ℝ), ∃ G : Set (W U), IsOpen G ∧ K ⊆ G ∧
      ContMDiffOn (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞ F.flow (Ioo (-δ) δ ×ˢ G) ∧
      MapsTo F.flow (Icc (-δ) δ ×ˢ G) R := by
  choose D hD hDx hDs using F.smooth_near_zero
  let J := ⋃ x, D x
  have hJ : IsOpen J := isOpen_iUnion hD
  have hJsm : ContMDiffOn (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞ F.flow J := by
    intro q hq; obtain ⟨x,hqx⟩ := mem_iUnion.1 hq
    exact ((hDs x).contMDiffAt ((hD x).mem_nhds hqx)).contMDiffWithinAt
  let A := J ∩ F.flow ⁻¹' R
  have hA : IsOpen A := hJsm.continuousOn.isOpen_inter_preimage hJ hR
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ A := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩; have htz : t = 0 := ht; subst t
    exact ⟨mem_iUnion.2 ⟨x,hDx x⟩,by change F.flow (0,x) ∈ R; rw [F.zero]; exact hKR hx⟩
  obtain ⟨T,G,hT,hG,hz,hKG,hTG⟩ := generalized_tube_lemma isCompact_singleton hK hA hsub
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp hT 0 (hz (by simp))
  have hTime : Icc (-(a/2)) (a/2) ⊆ T := fun t ht => hball (by
    change dist t 0 < a; rw [Real.dist_eq,sub_zero]; exact (abs_le.2 ht).trans_lt (by linarith))
  have hsmall : Icc (-(a/2)) (a/2) ×ˢ G ⊆ A := (Set.prod_mono hTime Subset.rfl).trans hTG
  exact ⟨a/2,by positivity,G,hG,hKG,hJsm.mono ((Set.prod_mono Ioo_subset_Icc_self Subset.rfl).trans (hsmall.trans inter_subset_left)),
    fun _ h => (hsmall h).2⟩

/-- General `CollaredFace` construction from a `FaceLocalChart` atlas + transverse ambient flow. -/
def collaredFace_of_flow {S C F : Set (W U)}
    (DS : ∀ x : S, ShellLocalChart C x) (hFS : F ⊆ S) (hFn : F.Nonempty)
    (DF : ∀ a : F, FaceLocalChart F a)
    {ρ : W U → ℝ} (hρ_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ)
    {V : NativeField U} (Ψ : NativeFlowFamily V)
    {ε : ℝ} (hε : 0 < ε) {Ucol : Set (W U)} (hUcol : IsOpen Ucol) (hFU : F ⊆ Ucol)
    (hsm_flow : ContMDiffOn (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞ Ψ.flow (Ioo (-ε) ε ×ˢ Ucol))
    (hρ_nn : ∀ x ∈ S ∩ Ucol, 0 ≤ ρ x)
    (hρ_lt : ∀ x ∈ S ∩ Ucol, ρ x < ε)
    (hρ_zero : ∀ x ∈ S ∩ Ucol, x ∈ F ↔ ρ x = 0)
    (hback : ∀ x ∈ S ∩ Ucol, Ψ.flow (-ρ x,x) ∈ F)
    (hfwd : ∀ a ∈ F, ∀ t ∈ Ico (0 : ℝ) ε, Ψ.flow (t,a) ∈ S ∩ Ucol ∧ ρ (Ψ.flow (t,a)) = t) :
    letI := shellChartedSpace DS
    CollaredFace S {x : S | x.val ∈ F} := by
  classical
  letI := shellChartedSpace DS
  haveI : IsManifold triadModel ∞ S := shellIsManifold DS
  let a0 : F := ⟨hFn.choose,hFn.choose_spec⟩
  let s0 : S := ⟨a0.val,hFS a0.property⟩
  let eF : F ≃ₜ {x : S | x.val ∈ F} :=
    { toFun := fun a => ⟨⟨a.val,hFS a.property⟩,a.property⟩
      invFun := fun a => ⟨a.val.val,a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  letI : ChartedSpace (EuclideanHalfSpace 4) F := faceChartedSpace DF
  haveI : IsManifold (𝓡∂ 4) ∞ F := faceIsManifold DF
  letI : ChartedSpace (EuclideanHalfSpace 4) {x : S | x.val ∈ F} :=
    TriadContractR5.carrierCharts (H := EuclideanHalfSpace 4) eF
  haveI hMF : IsManifold (𝓡∂ 4) ∞ {x : S | x.val ∈ F} := TriadContractR5.carrier_manifold (𝓡∂ 4) eF
  let hDF := TriadContractR5.carrierDiffeomorph (𝓡∂ 4) eF
  have hval_eq : (Subtype.val : {x : S | x.val ∈ F} → S) = (fun a : F => (⟨a.val,hFS a.property⟩ : S)) ∘ hDF.symm := rfl
  have hsm_val : ContMDiff (𝓡∂ 4) triadModel ∞ (Subtype.val : {x : S | x.val ∈ F} → S) := by
    rw [hval_eq]
    have hinc : ContMDiff (𝓡∂ 4) triadModel ∞ (fun a : F => (⟨a.val,hFS a.property⟩ : S)) :=
      fun a => shell_contMDiffAt_of_ambient DS (continuous_subtype_val.subtype_mk _).continuousAt (faceInclusionSmooth DF a)
    exact hinc.comp hDF.symm.contMDiff
  let toF0 : S → F × EuclideanHalfSpace 1 := fun x =>
    if h : x.val ∈ Ucol then
      (⟨Ψ.flow (-ρ x.val,x.val),hback x.val ⟨x.property,h⟩⟩,
       ⟨toLp 2 (fun _ => ρ x.val),by simp [hρ_nn x.val ⟨x.property,h⟩]⟩)
    else (a0,CompactTriadInterface.collarZero)
  let invF0 : F × EuclideanHalfSpace 1 → S := fun p =>
    if h : p.2.val 0 < ε then
      ⟨Ψ.flow (p.2.val 0,p.1.val),(hfwd p.1.val p.1.property (p.2.val 0) ⟨p.2.property,h⟩).1.1⟩
    else s0
  have htoF0 (x : S) (hx : x.val ∈ Ucol) :
      (toF0 x).1.val = Ψ.flow (-ρ x.val,x.val) ∧ (toF0 x).2.val 0 = ρ x.val := by
    dsimp only [toF0]; rw [dite_eq_left hx]; exact ⟨rfl,rfl⟩
  have hinvF0 (p : F × EuclideanHalfSpace 1) (hp : p.2.val 0 < ε) :
      (invF0 p).val = Ψ.flow (p.2.val 0,p.1.val) := by
    dsimp only [invF0]; rw [dite_eq_left hp]
  let col0 : OpenPartialHomeomorph S (F × EuclideanHalfSpace 1) :=
    { toFun := toF0
      invFun := invF0
      source := {x : S | x.val ∈ Ucol}
      target := {p : F × EuclideanHalfSpace 1 | p.2.val 0 < ε}
      map_source' := fun x hx => by
        change (toF0 x).2.val 0 < ε; rw [(htoF0 x hx).2]; exact hρ_lt x.val ⟨x.property,hx⟩
      map_target' := fun p hp => by
        change (invF0 p).val ∈ Ucol; rw [hinvF0 p hp]
        exact (hfwd p.1.val p.1.property (p.2.val 0) ⟨p.2.property,hp⟩).1.2
      left_inv' := fun x hx => by
        have hlt : (toF0 x).2.val 0 < ε := by rw [(htoF0 x hx).2]; exact hρ_lt x.val ⟨x.property,hx⟩
        apply Subtype.ext; rw [hinvF0 _ hlt,(htoF0 x hx).2,(htoF0 x hx).1,← Ψ.add,add_neg_cancel,Ψ.zero]
      right_inv' := fun p hp => by
        have hfw := hfwd p.1.val p.1.property (p.2.val 0) ⟨p.2.property,hp⟩
        have hin : (invF0 p).val ∈ Ucol := by rw [hinvF0 p hp]; exact hfw.1.2
        apply Prod.ext
        · apply Subtype.ext; rw [(htoF0 _ hin).1,hinvF0 p hp,hfw.2,← Ψ.add,neg_add_cancel,Ψ.zero]
        · apply Subtype.ext; ext i; fin_cases i; change (toF0 (invF0 p)).2.val 0 = p.2.val 0
          rw [(htoF0 _ hin).2,hinvF0 p hp,hfw.2]
      open_source := hUcol.preimage continuous_subtype_val
      open_target := isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const
      continuousOn_toFun := by
        have h1 : ContinuousOn (fun x : S => (toF0 x).1) {x : S | x.val ∈ Ucol} := by
          refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
          have hfl : ContinuousOn (fun x : S => Ψ.flow (-ρ x.val,x.val)) {x : S | x.val ∈ Ucol} :=
            hsm_flow.continuousOn.comp (((hρ_sm.continuous.comp continuous_subtype_val).neg).prodMk continuous_subtype_val).continuousOn
              (fun x hx => ⟨⟨by linarith [hρ_lt x.val ⟨x.property,hx⟩],by linarith [hρ_nn x.val ⟨x.property,hx⟩]⟩,hx⟩)
          exact hfl.congr fun x hx => (htoF0 x hx).1
        have h2 : ContinuousOn (fun x : S => (toF0 x).2) {x : S | x.val ∈ Ucol} := by
          refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
          exact (((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
            (continuous_pi fun _ => hρ_sm.continuous.comp continuous_subtype_val)).continuousOn.congr
            fun x hx => by ext i; fin_cases i; exact (htoF0 x hx).2)
        exact h1.prodMk h2
      continuousOn_invFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        have hfl : ContinuousOn (fun p : F × EuclideanHalfSpace 1 => Ψ.flow (p.2.val 0,p.1.val))
            {p : F × EuclideanHalfSpace 1 | p.2.val 0 < ε} :=
          hsm_flow.continuousOn.comp
            ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (continuous_subtype_val.comp continuous_snd)).prodMk
              (continuous_subtype_val.comp continuous_fst)).continuousOn)
            (fun p hp => ⟨⟨by linarith [p.2.property],hp⟩,hFU p.1.property⟩)
        exact hfl.congr fun p hp => hinvF0 p hp }
  have hsm_S : ContMDiff triadModel nativeModel ∞ (Subtype.val : S → W U) := shellInclusionSmooth DS
  have hc0_fwd : ContMDiffOn triadModel triadModel ∞ col0 col0.source := by
    intro x hx
    have hρx : ContMDiffAt triadModel 𝓘(ℝ) ∞ (fun y : S => ρ y.val) x := (hρ_sm x.val).comp x (hsm_S x)
    have hpair : ContMDiffAt triadModel (𝓘(ℝ,ℝ).prod nativeModel) ∞ (fun y : S => (-ρ y.val,y.val)) x :=
      hρx.neg.prodMk (hsm_S x)
    have hmem : (-ρ x.val,x.val) ∈ Ioo (-ε) ε ×ˢ Ucol :=
      ⟨⟨by linarith [hρ_lt x.val ⟨x.property,hx⟩],by linarith [hρ_nn x.val ⟨x.property,hx⟩]⟩,hx⟩
    have hfl_at : ContMDiffAt triadModel nativeModel ∞ (fun y : S => (col0 y).1.val) x :=
      ((hsm_flow.contMDiffAt ((isOpen_Ioo.prod hUcol).mem_nhds hmem)).comp x hpair).congr_of_eventuallyEq
        (Filter.mem_of_superset (col0.open_source.mem_nhds hx) fun y hy => (htoF0 y hy).1)
    have h1 : ContMDiffAt triadModel (𝓡∂ 4) ∞ (fun y : S => (col0 y).1) x :=
      face_contMDiffAt_of_ambient DF ((col0.continuousOn.continuousAt (col0.open_source.mem_nhds hx)).fst) hfl_at
    have h2 : ContMDiffAt triadModel (𝓡∂ 1) ∞ (fun y : S => (col0 y).2) x :=
      contMDiffAt_halfSpace1 ((col0.continuousOn.continuousAt (col0.open_source.mem_nhds hx)).snd)
        (hρx.congr_of_eventuallyEq (Filter.mem_of_superset (col0.open_source.mem_nhds hx) fun y hy => (htoF0 y hy).2))
    exact (h1.prodMk h2).contMDiffWithinAt
  have hc0_inv : ContMDiffOn triadModel triadModel ∞ col0.symm col0.target := by
    intro p hp
    have ht_sm : ContMDiffAt triadModel 𝓘(ℝ) ∞ (fun q : F × EuclideanHalfSpace 1 => q.2.val 0) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.contMDiffAt.comp p
        ((𝓡∂ 1).contMDiff.contMDiffAt.comp p contMDiffAt_snd)
    have ha_sm : ContMDiffAt triadModel nativeModel ∞ (fun q : F × EuclideanHalfSpace 1 => q.1.val) p :=
      (faceInclusionSmooth DF p.1).comp p contMDiffAt_fst
    have hmem : (p.2.val 0,p.1.val) ∈ Ioo (-ε) ε ×ˢ Ucol := ⟨⟨by linarith [p.2.property],hp⟩,hFU p.1.property⟩
    have hfl_at : ContMDiffAt triadModel nativeModel ∞ (fun q : F × EuclideanHalfSpace 1 => (col0.symm q).val) p :=
      ((hsm_flow.contMDiffAt ((isOpen_Ioo.prod hUcol).mem_nhds hmem)).comp p (ht_sm.prodMk ha_sm)).congr_of_eventuallyEq
        (Filter.mem_of_superset (col0.open_target.mem_nhds hp) fun q hq => hinvF0 q hq)
    exact (shell_contMDiffAt_of_ambient DS (col0.continuousOn_symm.continuousAt (col0.open_target.mem_nhds hp)) hfl_at).contMDiffWithinAt
  let col := col0.trans (eF.prodCongr (Homeomorph.refl _)).toOpenPartialHomeomorph
  have hfwd_sm : ContMDiffOn triadModel triadModel ∞ col col.source :=
    (hDF.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞)).contMDiff.comp_contMDiffOn (hc0_fwd.mono fun _ hx => hx.1)
  have hinv_sm : ContMDiffOn triadModel triadModel ∞ col.symm col.target :=
    hc0_inv.comp (hDF.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞)).symm.contMDiff.contMDiffOn fun _ hx => hx.2
  let cz := CompactTriadInterface.collarZero
  have hzi : ∀ a : {x : S | x.val ∈ F}, (a,cz) ∈ col.target := fun _ => ⟨trivial,by change (0 : ℝ) < ε; exact hε⟩
  have hze : ∀ a : {x : S | x.val ∈ F}, col.symm (a,cz) = a.val := fun a => by
    apply Subtype.ext; change (invF0 (eF.symm a,cz)).val = a.val.val
    rw [hinvF0 _ (show (cz : EuclideanHalfSpace 1).val 0 < ε from hε)]; exact Ψ.zero a.val.val
  have hfi : ∀ x ∈ col.source, x.val ∈ F ↔ (col x).2.val 0 = 0 := fun x hx => by
    change x.val ∈ F ↔ (toF0 x).2.val 0 = 0; rw [(htoF0 x hx.1).2]; exact hρ_zero x.val ⟨x.property,hx.1⟩
  exact ⟨inferInstance,hMF,hsm_val,collaredFace_tangent_of_collar hsm_val col hzi hze hfwd_sm,
    col,hzi,hze,hfi,hfwd_sm,hinv_sm⟩

end Poincare4D.H2N
