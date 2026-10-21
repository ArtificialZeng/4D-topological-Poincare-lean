import ActualFiniteSlabSmoothFactor

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCutCollarDiffeomorph
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners ActualSlabCutCollars ActualSmoothCutCollars
open ActualSmoothCutCollarInverses RegularLevelSmoothTransport
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem collarTime_val_smooth (ε : ℝ) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ (fun u : collarTime ε => u.val.val 0) :=
  halfLineVal_smooth.comp contMDiff_subtype_val

/-- A real smooth clock valued in this genuine open halfspace interval
is smooth in the halfspace-time model. The reverse direction uses the
proved model-range lift on nonnegative values, not an assumed Ico atlas. -/
theorem collarTime_contMDiff_iff (ε : ℝ)
    {F G X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace X] [ChartedSpace G X] (f : X → collarTime ε) :
    ContMDiff J (𝓡∂ 1) ∞ f ↔
      ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun x => (f x).val.val 0) := by
  constructor
  · intro hf
    exact (collarTime_val_smooth ε).comp hf
  · intro hf
    have hh : ContMDiff J (𝓡∂ 1) ∞
        (fun x => halfLineOfReal ((f x).val.val 0)) :=
      contMDiffOn_univ.mp (contMDiffOn_halfLineOfReal hf.contMDiffOn
        (fun x _ => (f x).val.property))
    have hv : ContMDiff J (𝓡∂ 1) ∞ (Subtype.val ∘ f) := by
      convert hh using 1
      funext x
      exact (halfLineOfReal_inverse (f x).val).symm
    exact (ContMDiff.subtypeVal_comp_iff (I := J) (I' := 𝓡∂ 1) (collarTime ε) f).mp hv

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P}

/-- Forward C∞ into the ACTUAL finite slab atlas, obtained by the new true
initial criterion and the existing same-flow ambient extension equality. -/
theorem lowerHalfspaceHomeomorph_smooth (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε))
    (A : FiniteMarkedSlabCornerAtlas R n m) :
    let _ := finiteSlabChartedSpace A
    let _ := lowerFaceChartedSpace R n m hab
    ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) cornerModel5 ∞
      (lowerHalfspaceHomeomorph R n m hab hε hεab B) := by
  let _ := finiteSlabChartedSpace A
  let _ := lowerFaceChartedSpace R n m hab
  let C := smoothLowerCutCollarOfFlow R n m hab hε hεab B
  let H := lowerHalfspaceHomeomorph R n m hab hε hεab B
  have ht : ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞
      (fun q : lowerFace R n m × collarTime ε => (q.1,q.2.val.val 0)) :=
    contMDiff_fst.prodMk ((collarTime_val_smooth ε).comp contMDiff_snd)
  have hn : ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) nativeModel ∞
      (fun q => (H q).val.val) := by
    have h := C.extension_smooth.comp ht
    convert h using 1
    funext q
    exact (C.extension_eq (q.1,collarTimeHomeomorph ε q.2)).symm
  have hs : ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) cornerModel5 ∞
      (fun q => (H q).val) :=
    (finiteSlab_contMDiff_iff R n m A (f := fun q => (H q).val) le_rfl).mpr hn
  exact (ContMDiff.subtypeVal_comp_iff (I := (𝓡∂ 4).prod (𝓡∂ 1))
    (I' := cornerModel5) (lowerCutOpen R n m ε) H).mp hs

theorem upperHalfspaceHomeomorph_smooth (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m))
    (A : FiniteMarkedSlabCornerAtlas R n m) :
    let _ := finiteSlabChartedSpace A
    let _ := upperFaceChartedSpace R n m hab
    ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) cornerModel5 ∞
      (upperHalfspaceHomeomorph R n m hab hε hεab B) := by
  let _ := finiteSlabChartedSpace A
  let _ := upperFaceChartedSpace R n m hab
  let C := smoothUpperCutCollarOfFlow R n m hab hε hεab B
  let H := upperHalfspaceHomeomorph R n m hab hε hεab B
  have ht : ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞
      (fun q : upperFace R n m × collarTime ε => (q.1,q.2.val.val 0)) :=
    contMDiff_fst.prodMk ((collarTime_val_smooth ε).comp contMDiff_snd)
  have hn : ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) nativeModel ∞
      (fun q => (H q).val.val) := by
    have h := C.extension_smooth.comp ht
    convert h using 1
    funext q
    exact (C.extension_eq (q.1,collarTimeHomeomorph ε q.2)).symm
  have hs : ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) cornerModel5 ∞
      (fun q => (H q).val) :=
    (finiteSlab_contMDiff_iff R n m A (f := fun q => (H q).val) le_rfl).mpr hn
  exact (ContMDiff.subtypeVal_comp_iff (I := (𝓡∂ 4).prod (𝓡∂ 1))
    (I' := cornerModel5) (upperCutOpen R n m ε) H).mp hs

/-- The SAME actual inverse is now smooth into face × genuine halfspace
time, including zero and both physical corner edges. -/
theorem lowerHalfspaceHomeomorph_symm_smooth (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε))
    (A : FiniteMarkedSlabCornerAtlas R n m) :
    let _ := finiteSlabChartedSpace A
    let _ := lowerFaceChartedSpace R n m hab
    ContMDiff cornerModel5 ((𝓡∂ 4).prod (𝓡∂ 1)) ∞
      (lowerHalfspaceHomeomorph R n m hab hε hεab B).symm := by
  let _ := finiteSlabChartedSpace A
  let _ := lowerFaceChartedSpace R n m hab
  let C := smoothLowerCutCollarOfFlow R n m hab hε hεab B
  let H := lowerHalfspaceHomeomorph R n m hab hε hεab B
  have hp := lowerInverseCoordinates_smooth R n m hab hε hεab B A
  have hf : ContMDiff cornerModel5 (𝓡∂ 4) ∞ (fun z => (H.symm z).1) := by
    have h := contMDiff_fst.comp hp
    convert h using 1
    funext z
    rfl
  have ht : ContMDiff cornerModel5 𝓘(ℝ,ℝ) ∞
      (fun z => (H.symm z).2.val.val 0) := by
    have h := contMDiff_snd.comp hp
    convert h using 1
    funext z
    exact halfLineOfReal_readout (C.topological.homeo.symm z).2.property.1
  exact hf.prodMk ((collarTime_contMDiff_iff ε (fun z => (H.symm z).2)).mpr ht)

theorem upperHalfspaceHomeomorph_symm_smooth (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m))
    (A : FiniteMarkedSlabCornerAtlas R n m) :
    let _ := finiteSlabChartedSpace A
    let _ := upperFaceChartedSpace R n m hab
    ContMDiff cornerModel5 ((𝓡∂ 4).prod (𝓡∂ 1)) ∞
      (upperHalfspaceHomeomorph R n m hab hε hεab B).symm := by
  let _ := finiteSlabChartedSpace A
  let _ := upperFaceChartedSpace R n m hab
  let C := smoothUpperCutCollarOfFlow R n m hab hε hεab B
  let H := upperHalfspaceHomeomorph R n m hab hε hεab B
  have hp := upperInverseCoordinates_smooth R n m hab hε hεab B A
  have hf : ContMDiff cornerModel5 (𝓡∂ 4) ∞ (fun z => (H.symm z).1) := by
    have h := contMDiff_fst.comp hp
    convert h using 1
    funext z
    rfl
  have ht : ContMDiff cornerModel5 𝓘(ℝ,ℝ) ∞
      (fun z => (H.symm z).2.val.val 0) := by
    have h := contMDiff_snd.comp hp
    convert h using 1
    funext z
    exact halfLineOfReal_readout (C.topological.homeo.symm z).2.property.1
  exact hf.prodMk ((collarTime_contMDiff_iff ε (fun z => (H.symm z).2)).mpr ht)

/-- Halfspace reparameterization retains the literal lower inclusion, exact
original height and BOTH physical-end iff laws on the entire source. -/
theorem lowerHalfspaceHomeomorph_laws (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε)) :
    let H := lowerHalfspaceHomeomorph R n m hab hε hεab B
    (∀ x : lowerFace R n m,
      (H (x,(collarTimeHomeomorph ε).symm ⟨0,le_rfl,hε⟩)).val=x.val) ∧
    (∀ q, R.function (H q).val.val=R.inputs.level n+q.2.val.val 0) ∧
    (∀ q, (H q).val∈bottomFace R n m ↔ q.1.val∈bottomFace R n m) ∧
    (∀ q, (H q).val∈topFace R n m ↔ q.1.val∈topFace R n m) := by
  let C := smoothLowerCutCollarOfFlow R n m hab hε hεab B
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    exact (congrArg (fun t => (C.topological.homeo (x,t)).val)
      ((collarTimeHomeomorph ε).apply_symm_apply ⟨0,le_rfl,hε⟩)).trans (C.topological.zero x)
  · intro q
    exact C.topological.height (q.1,collarTimeHomeomorph ε q.2)
  · intro q
    exact C.topological.bottom (q.1,collarTimeHomeomorph ε q.2)
  · intro q
    exact C.topological.top (q.1,collarTimeHomeomorph ε q.2)

theorem upperHalfspaceHomeomorph_laws (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m)) :
    let H := upperHalfspaceHomeomorph R n m hab hε hεab B
    (∀ x : upperFace R n m,
      (H (x,(collarTimeHomeomorph ε).symm ⟨0,le_rfl,hε⟩)).val=x.val) ∧
    (∀ q, R.function (H q).val.val=R.inputs.level m-q.2.val.val 0) ∧
    (∀ q, (H q).val∈bottomFace R n m ↔ q.1.val∈bottomFace R n m) ∧
    (∀ q, (H q).val∈topFace R n m ↔ q.1.val∈topFace R n m) := by
  let C := smoothUpperCutCollarOfFlow R n m hab hε hεab B
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    exact (congrArg (fun t => (C.topological.homeo (x,t)).val)
      ((collarTimeHomeomorph ε).apply_symm_apply ⟨0,le_rfl,hε⟩)).trans (C.topological.zero x)
  · intro q
    exact C.topological.height (q.1,collarTimeHomeomorph ε q.2)
  · intro q
    exact C.topological.bottom (q.1,collarTimeHomeomorph ε q.2)
  · intro q
    exact C.topological.top (q.1,collarTimeHomeomorph ε q.2)

/-- From original R alone, produce the actual finite slab atlas, common
positive width and both original compact-field flows. The complete literal
lower and upper collars are smooth in BOTH directions in their genuine
face-times-halfspace models and the SAME whole finite-slab atlas. -/
theorem exists_actual_cut_collar_diffeomorphisms
    (R : OriginalRealization U) (n m : ℕ) (hab : R.inputs.level n<R.inputs.level m) :
    ∃ A : FiniteMarkedSlabCornerAtlas R n m,
    ∃ ε : ℝ, ∃ hε : 0<ε, ∃ hεab : ε<R.inputs.level m-R.inputs.level n,
    ∃ Bl : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε),
    ∃ Bu : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m),
      let _ := finiteSlabChartedSpace A
      let _ := lowerFaceChartedSpace R n m hab
      let _ := upperFaceChartedSpace R n m hab
      (ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) cornerModel5 ∞
          (lowerHalfspaceHomeomorph R n m hab hε hεab Bl) ∧
        ContMDiff cornerModel5 ((𝓡∂ 4).prod (𝓡∂ 1)) ∞
          (lowerHalfspaceHomeomorph R n m hab hε hεab Bl).symm) ∧
      (ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) cornerModel5 ∞
          (upperHalfspaceHomeomorph R n m hab hε hεab Bu) ∧
        ContMDiff cornerModel5 ((𝓡∂ 4).prod (𝓡∂ 1)) ∞
          (upperHalfspaceHomeomorph R n m hab hε hεab Bu).symm) := by
  obtain ⟨A⟩ := exists_actual_finite_slab_corner_atlas R n m hab
  obtain ⟨ε,hε,hεab,hl,hu⟩ := exists_actual_cut_regular_bands R n m hab
  obtain ⟨Bl⟩ := exists_actual_ds177_regular_flow R (R.inputs.level n) (R.inputs.level n+ε)
    (fun x hx => (hl _ hx).1 x rfl)
    (fun x hx => (hl _ hx).2.1 x rfl)
    (fun x hx => (hl _ hx).2.2 x rfl)
  obtain ⟨Bu⟩ := exists_actual_ds177_regular_flow R (R.inputs.level m-ε) (R.inputs.level m)
    (fun x hx => (hu _ hx).1 x rfl)
    (fun x hx => (hu _ hx).2.1 x rfl)
    (fun x hx => (hu _ hx).2.2 x rfl)
  exact ⟨A,ε,hε,hεab,Bl,Bu,
    ⟨lowerHalfspaceHomeomorph_smooth R n m hab hε hεab Bl A,
      lowerHalfspaceHomeomorph_symm_smooth R n m hab hε hεab Bl A⟩,
    ⟨upperHalfspaceHomeomorph_smooth R n m hab hε hεab Bu A,
      upperHalfspaceHomeomorph_symm_smooth R n m hab hε hεab Bu A⟩⟩

end Poincare4D.ActualCutCollarDiffeomorph
