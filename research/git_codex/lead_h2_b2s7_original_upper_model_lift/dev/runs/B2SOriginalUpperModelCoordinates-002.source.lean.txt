import B2SOriginalUpperModelLift

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

def upperModelHeight (C : NativePair S) : (Fin 5 → ℝ) → ℝ :=
  morseNormalForm (upperNativeChart C).hk (S.f C.q)

def upperModelSectionCoord (C : NativePair S) (cq : ℝ) : (Fin 5 → ℝ) → (Fin 5 → ℝ) :=
  modelLift (upperNativeChart C).hk (S.f C.q) cq

/-- Restore the section coordinate, then run the original flow for the height drop. -/
def upperModelInverse (C : NativePair S) (cq : ℝ) (z : Fin 5 → ℝ) : W U :=
  C.flow.flow (cq - upperModelHeight C z) ((upperNativeChart C).χ (upperModelSectionCoord C cq z))

def upperModelInverseDomain (C : NativePair S) (cq ρ : ℝ) : Set (Fin 5 → ℝ) :=
  {z | upperModelHeight C z < cq ∧ negPart (upperNativeChart C).hk z ≠ 0} ∩
    upperModelSectionCoord C cq ⁻¹' upperModelPatch C ρ

def upperModelTarget (C : NativePair S) (cq ρ : ℝ) : Set (Fin 5 → ℝ) :=
  upperModelInverseDomain C cq ρ ∩ upperModelInverse C cq ⁻¹' upperModelDomain C cq ρ

omit [T2Space P] in
private theorem contDiffAt_upperModelSectionCoord (C : NativePair S) {cq : ℝ}
    (hcq : cq < S.f C.q) {z : Fin 5 → ℝ} (hz : negPart (upperNativeChart C).hk z ≠ 0) :
    ContDiffAt ℝ ∞ (upperModelSectionCoord C cq) z := by
  let d := upperNativeChart C
  have hopen : IsOpen {w : ℝ × (Fin 5 → ℝ) | w.1 < S.f C.q ∧ negPart d.hk w.2 ≠ 0} :=
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_ne_fun ((continuous_negPart d.hk).comp continuous_snd) continuous_const)
  have hmem : (cq, z) ∈ {w : ℝ × (Fin 5 → ℝ) | w.1 < S.f C.q ∧ negPart d.hk w.2 ≠ 0} :=
    ⟨hcq, hz⟩
  have h := (contDiffOn_modelLift d.hk (S.f C.q)).contDiffAt (hopen.mem_nhds hmem)
  exact h.comp z ((contDiffAt_const (c := cq)).prodMk contDiffAt_id)

omit [T2Space P] in
private theorem isOpen_upperModelInverseDomain (C : NativePair S) {cq ρ : ℝ}
    (hcq : cq < S.f C.q) : IsOpen (upperModelInverseDomain C cq ρ) := by
  let d := upperNativeChart C
  have hA : IsOpen {z | upperModelHeight C z < cq ∧ negPart d.hk z ≠ 0} :=
    (isOpen_lt (ModelField.contDiff_nf d.hk (S.f C.q)).continuous continuous_const).inter
      (isOpen_ne_fun (continuous_negPart d.hk) continuous_const)
  have hB : IsOpen (upperModelPatch C ρ) :=
    (isOpen_morseNorm_lt ρ).inter (isOpen_ne_fun (continuous_negPart d.hk) continuous_const)
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact inter_mem (hA.mem_nhds hz.1)
    ((contDiffAt_upperModelSectionCoord C hcq hz.1.2).continuousAt (hB.mem_nhds hz.2))

omit [T2Space P] in
private theorem contMDiffAt_upperModelInverse (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hcq : cq < S.f C.q)
    {z : Fin 5 → ℝ} (hz : z ∈ upperModelInverseDomain C cq ρ) :
    ContMDiffAt 𝓘(ℝ, Fin 5 → ℝ) fiveModel ∞ (upperModelInverse C cq) z := by
  let d := upperNativeChart C
  have hy : upperModelSectionCoord C cq z ∈ upperModelPatch C ρ := hz.2
  have hsection := (contDiffAt_upperModelSectionCoord C hcq hz.1.2).contMDiffAt
  have hχ := (d.contMDiffAt_chart (d.mem_ball_of_le (hy.1.le.trans hρ))).comp z hsection
  have ht : ContMDiffAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ℝ) ∞ (fun w => cq - upperModelHeight C w) z :=
    (contDiffAt_const.sub (ModelField.contDiff_nf d.hk (S.f C.q)).contDiffAt).contMDiffAt
  exact C.flow.smooth.contMDiffAt.comp z (ht.prodMk hχ)

theorem isOpen_upperModelTarget (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hcq : cq < S.f C.q) :
    IsOpen (upperModelTarget C cq ρ) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact inter_mem ((isOpen_upperModelInverseDomain C hcq).mem_nhds hz.1)
    ((contMDiffAt_upperModelInverse C hρ hcq hz.1).continuousAt
      ((isOpen_upperModelDomain C hρ).mem_nhds hz.2))

private theorem lift_preserves_invariants {n k : ℕ} (hk : k ≤ n) {c s : ℝ} {y : Fin n → ℝ}
    (hs : s < c) (hy : negPart hk y ≠ 0) :
    negPart hk (modelLift hk c s y) ≠ 0 ∧
      ∀ t, modelLift hk c t (modelLift hk c s y) = modelLift hk c t y := by
  have h := modelLift_spec hk hs hy
  have hne : negPart hk (modelLift hk c s y) ≠ 0 := by
    intro he
    rw [he, smul_zero] at h
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hy)) hy h.2.1.symm
  exact ⟨hne, fun _ => modelLift_congr hk hne hy h.2.1 h.2.2.1⟩

omit [T2Space P] in
private theorem upperModelLift_inverse_data (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hc : cq ∈ Icc C.a C.b) (hcq : cq < S.f C.q)
    {x : W U} (hx : x ∈ upperModelDomain C cq ρ) :
    upperModelInverse C cq (upperModelLift C cq x) = x ∧
    upperModelLift C cq x ∈ upperModelTarget C cq ρ := by
  let d := upperNativeChart C
  let y := d.χ.symm (C.flow.π cq x)
  have hs : S.f x < S.f C.q := hx.1.1.trans hcq
  obtain ⟨w, hw, he⟩ := hx.2
  have hsource : w ∈ d.χ.source := d.hsrc w (hw.1.le.trans hρ)
  have hy : y = w := by dsimp [y]; rw [← he, d.χ.left_inv hsource]
  have hyneg : negPart d.hk y ≠ 0 := hy.symm ▸ hw.2
  have hynf : morseNormalForm d.hk (S.f C.q) y = cq := upperModelProjection_height C hρ hc hx
  have h := lift_preserves_invariants d.hk hs hyneg
  have hsection : upperModelSectionCoord C cq (upperModelLift C cq x) = y := by
    change modelLift d.hk (S.f C.q) cq (modelLift d.hk (S.f C.q) (S.f x) y) = y
    rw [h.2, ← hynf]
    exact (modelLift_spec d.hk hs hyneg).2.2.2 (hynf.symm ▸ hcq)
  have hheight : upperModelHeight C (upperModelLift C cq x) = S.f x := upperModelLift_height C hρ hcq hx
  have hinv : upperModelInverse C cq (upperModelLift C cq x) = x := by
    unfold upperModelInverse
    change C.flow.flow (cq - upperModelHeight C (upperModelLift C cq x))
      (d.χ (upperModelSectionCoord C cq (upperModelLift C cq x))) = x
    rw [hheight, hsection, hy, he]
    unfold RelativeGradientFlow.π
    rw [C.flow.add, show S.f x - cq + (cq - S.f x) = 0 by ring, C.flow.flow_zero]
  refine ⟨hinv, ⟨⟨⟨hheight ▸ ?_, h.1⟩, ?_⟩, ?_⟩⟩
  · exact hx.1.1
  · change upperModelSectionCoord C cq (upperModelLift C cq x) ∈ upperModelPatch C ρ
    rwa [hsection, hy]
  · change upperModelInverse C cq (upperModelLift C cq x) ∈ upperModelDomain C cq ρ
    rwa [hinv]

private theorem level_time_unique_of_hasDerivAt {φ : ℝ → ℝ} (hanti : Antitone φ)
    {t u : ℝ} (h : φ u = φ t) (hd : HasDerivAt φ (-1) t) : u = t := by
  by_contra hne
  have hlt : min t u < max t u := min_lt_max.mpr (Ne.symm hne)
  have ht : t ∈ uIcc t u := left_mem_uIcc
  have hU : UniqueDiffWithinAt ℝ (uIcc t u) t := uniqueDiffOn_Icc hlt t ht
  have hconst (v : ℝ) (hv : v ∈ uIcc t u) : φ v = φ t := by
    rw [mem_uIcc] at hv
    rcases hv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact le_antisymm (hanti h₁) (h ▸ hanti h₂)
    · exact le_antisymm (h ▸ hanti h₁) (hanti h₂)
  have hd0 : HasDerivWithinAt φ 0 (uIcc t u) t :=
    (hasDerivWithinAt_const t (uIcc t u) (φ t)).congr hconst rfl
  have he := hU.eq_deriv _ hd.hasDerivWithinAt hd0
  norm_num at he

omit [T2Space P] in
private theorem upperModelInverse_right_inv (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hc : cq ∈ Icc C.a C.b) (hcq : cq < S.f C.q)
    {z : Fin 5 → ℝ} (hz : z ∈ upperModelTarget C cq ρ) :
    upperModelLift C cq (upperModelInverse C cq z) = z := by
  let d := upperNativeChart C
  let y := upperModelSectionCoord C cq z
  let a := d.χ y
  let T := cq - upperModelHeight C z
  let x := upperModelInverse C cq z
  let t := S.f x - cq
  have hzneg : negPart d.hk z ≠ 0 := hz.1.1.2
  have hy : morseNorm 5 y ≤ d.R := (show y ∈ upperModelPatch C ρ from hz.1.2).1.le.trans hρ
  have ha : S.f a = cq := (d.hnorm y hy).trans (modelLift_spec d.hk hcq hzneg).1
  have hx : x ∈ upperModelDomain C cq ρ := hz.2
  have ht : S.f (C.flow.flow t x) = cq := C.flow.f_π
    (fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth) hc hx.1.2
  have hback : C.flow.flow (-T) x = a := C.flow.flow_neg_flow a T
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hunit : C.flow.flow t x ∈ C.strip.unitRegion := by
    refine ⟨ht.symm ▸ hc, fun p hp h => ?_⟩
    exact C.flow.π_notMem_closedSmallBall hx.1.2 p hp (C.strip.smallBall_subset_closedSmallBall p hp h)
  have hd := C.flow.hasDerivAt_f_flow hf x t
  rw [C.strip.dfV_eq_neg_one_of_mem_unitRegion hunit] at hd
  have hTt : -T = t := level_time_unique_of_hasDerivAt (C.flow.f_flow_antitone hf x)
    ((congrArg S.f hback).trans (ha.trans ht.symm)) hd
  have hπ : C.flow.π cq x = a := by change C.flow.flow t x = a; rwa [← hTt]
  have hxf : S.f x = upperModelHeight C z := by dsimp [T, t] at hTt; linarith
  have hznf : upperModelHeight C z < S.f C.q := hz.1.1.1.trans hcq
  change modelLift d.hk (S.f C.q) (S.f x) (d.χ.symm (C.flow.π cq x)) = z
  rw [hπ, show a = d.χ y from rfl, d.χ.left_inv (d.hsrc y hy), hxf]
  change modelLift d.hk (S.f C.q) (upperModelHeight C z) (modelLift d.hk (S.f C.q) cq z) = z
  rw [(lift_preserves_invariants d.hk hcq hzneg).2]
  exact (modelLift_spec d.hk hznf hzneg).2.2.2 hznf

/-- A genuine open partial homeomorphism with the literal native lift as forward map. -/
def upperModelTubeChart (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hc : cq ∈ Icc C.a C.b) (hcq : cq < S.f C.q) :
    OpenPartialHomeomorph (W U) (Fin 5 → ℝ) where
  toFun := upperModelLift C cq
  invFun := upperModelInverse C cq
  source := upperModelDomain C cq ρ
  target := upperModelTarget C cq ρ
  map_source' _ hx := (upperModelLift_inverse_data C hρ hc hcq hx).2
  map_target' _ hz := hz.2
  left_inv' _ hx := (upperModelLift_inverse_data C hρ hc hcq hx).1
  right_inv' _ hz := upperModelInverse_right_inv C hρ hc hcq hz
  open_source := isOpen_upperModelDomain C hρ
  open_target := isOpen_upperModelTarget C hρ hcq
  continuousOn_toFun := (contMDiffOn_upperModelLift C hρ hcq).continuousOn
  continuousOn_invFun _ hz := (contMDiffAt_upperModelInverse C hρ hcq hz.1).continuousAt.continuousWithinAt

omit [T2Space P] in
theorem contMDiffOn_upperModelInverse (C : NativePair S) {cq ρ : ℝ}
    (hρ : ρ ≤ (upperNativeChart C).R) (hcq : cq < S.f C.q) :
    ContMDiffOn 𝓘(ℝ, Fin 5 → ℝ) fiveModel ∞ (upperModelInverse C cq) (upperModelTarget C cq ρ) :=
  fun _ hz => (contMDiffAt_upperModelInverse C hρ hcq hz.1).contMDiffWithinAt

end Poincare4D.B2S
