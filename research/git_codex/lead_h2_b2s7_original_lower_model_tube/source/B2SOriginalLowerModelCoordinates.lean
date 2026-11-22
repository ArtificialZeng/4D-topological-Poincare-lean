import B2SOriginalLowerModelLift

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

def lowerModelHeight (C : NativePair S) : (Fin 5 → ℝ) → ℝ :=
  morseNormalForm (lowerChart C).hk (S.f C.p)

def lowerModelSectionCoord (C : NativePair S) (cp : ℝ) : (Fin 5 → ℝ) → (Fin 5 → ℝ) :=
  modelLift (lowerChart C).hk (S.f C.p) cp

/-- Restore the section coordinate, then run the original flow for the height drop. -/
def lowerModelInverse (C : NativePair S) (cp : ℝ) (z : Fin 5 → ℝ) : W U :=
  C.flow.flow (cp - lowerModelHeight C z) ((lowerChart C).χ (lowerModelSectionCoord C cp z))

def lowerModelInverseDomain (C : NativePair S) (cp ρ : ℝ) : Set (Fin 5 → ℝ) :=
  {z | cp < lowerModelHeight C z ∧ posPart (lowerChart C).hk z ≠ 0} ∩
    lowerModelSectionCoord C cp ⁻¹' lowerModelPatch C ρ

def lowerModelTarget (C : NativePair S) (cp ρ : ℝ) : Set (Fin 5 → ℝ) :=
  lowerModelInverseDomain C cp ρ ∩ lowerModelInverse C cp ⁻¹' lowerModelDomain C cp ρ

omit [T2Space P] in
private theorem contDiffAt_lowerModelSectionCoord (C : NativePair S) {cp : ℝ}
    (hcp : S.f C.p < cp) {z : Fin 5 → ℝ} (hz : posPart (lowerChart C).hk z ≠ 0) :
    ContDiffAt ℝ ∞ (lowerModelSectionCoord C cp) z := by
  let d := lowerChart C
  have hopen : IsOpen {w : ℝ × (Fin 5 → ℝ) | S.f C.p < w.1 ∧ posPart d.hk w.2 ≠ 0} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_ne_fun ((continuous_posPart d.hk).comp continuous_snd) continuous_const)
  have hmem : (cp, z) ∈ {w : ℝ × (Fin 5 → ℝ) | S.f C.p < w.1 ∧ posPart d.hk w.2 ≠ 0} :=
    ⟨hcp, hz⟩
  have h := (contDiffOn_modelLift d.hk (S.f C.p)).contDiffAt (hopen.mem_nhds hmem)
  exact h.comp z ((contDiffAt_const (c := cp)).prodMk contDiffAt_id)

omit [T2Space P] in
private theorem isOpen_lowerModelInverseDomain (C : NativePair S) {cp ρ : ℝ}
    (hcp : S.f C.p < cp) : IsOpen (lowerModelInverseDomain C cp ρ) := by
  let d := lowerChart C
  have hA : IsOpen {z | cp < lowerModelHeight C z ∧ posPart d.hk z ≠ 0} :=
    (isOpen_lt continuous_const (ModelField.contDiff_nf d.hk (S.f C.p)).continuous).inter
      (isOpen_ne_fun (continuous_posPart d.hk) continuous_const)
  have hB : IsOpen (lowerModelPatch C ρ) :=
    (isOpen_morseNorm_lt ρ).inter (isOpen_ne_fun (continuous_posPart d.hk) continuous_const)
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact inter_mem (hA.mem_nhds hz.1)
    ((contDiffAt_lowerModelSectionCoord C hcp hz.1.2).continuousAt (hB.mem_nhds hz.2))

omit [T2Space P] in
private theorem contMDiffAt_lowerModelInverse (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hcp : S.f C.p < cp)
    {z : Fin 5 → ℝ} (hz : z ∈ lowerModelInverseDomain C cp ρ) :
    ContMDiffAt 𝓘(ℝ, Fin 5 → ℝ) fiveModel ∞ (lowerModelInverse C cp) z := by
  let d := lowerChart C
  have hy : lowerModelSectionCoord C cp z ∈ lowerModelPatch C ρ := hz.2
  have hsection := (contDiffAt_lowerModelSectionCoord C hcp hz.1.2).contMDiffAt
  have hχ := (d.contMDiffAt_chart (d.mem_ball_of_le (hy.1.le.trans hρ))).comp z hsection
  have ht : ContMDiffAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ℝ) ∞ (fun w => cp - lowerModelHeight C w) z :=
    (contDiffAt_const.sub (ModelField.contDiff_nf d.hk (S.f C.p)).contDiffAt).contMDiffAt
  exact C.flow.smooth.contMDiffAt.comp z (ht.prodMk hχ)

theorem isOpen_lowerModelTarget (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hcp : S.f C.p < cp) :
    IsOpen (lowerModelTarget C cp ρ) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact inter_mem ((isOpen_lowerModelInverseDomain C hcp).mem_nhds hz.1)
    ((contMDiffAt_lowerModelInverse C hρ hcp hz.1).continuousAt
      ((isOpen_lowerModelDomain C hρ).mem_nhds hz.2))

private theorem lift_preserves_invariants {n k : ℕ} (hk : k ≤ n) {c s : ℝ} {y : Fin n → ℝ}
    (hs : c < s) (hy : posPart hk y ≠ 0) :
    posPart hk (modelLift hk c s y) ≠ 0 ∧
      ∀ t, modelLift hk c t (modelLift hk c s y) = modelLift hk c t y := by
  have h := modelLift_spec hk hs hy
  have hne : posPart hk (modelLift hk c s y) ≠ 0 := by
    intro he
    rw [he, smul_zero] at h
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hy)) hy h.2.1.symm
  exact ⟨hne, fun _ => modelLift_congr hk hne hy h.2.1 h.2.2.1⟩

omit [T2Space P] in
private theorem lowerModelLift_inverse_data (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hc : cp ∈ Icc C.a C.b) (hcp : S.f C.p < cp)
    {x : W U} (hx : x ∈ lowerModelDomain C cp ρ) :
    lowerModelInverse C cp (lowerModelLift C cp x) = x ∧
    lowerModelLift C cp x ∈ lowerModelTarget C cp ρ := by
  let d := lowerChart C
  let y := d.χ.symm (C.flow.π cp x)
  have hs : S.f C.p < S.f x := hcp.trans hx.1.1
  obtain ⟨w, hw, he⟩ := hx.2
  have hsource : w ∈ d.χ.source := d.hsrc w (hw.1.le.trans hρ)
  have hy : y = w := by dsimp [y]; rw [← he, d.χ.left_inv hsource]
  have hypos : posPart d.hk y ≠ 0 := hy.symm ▸ hw.2
  have hynf : morseNormalForm d.hk (S.f C.p) y = cp := lowerModelProjection_height C hρ hc hx
  have h := lift_preserves_invariants d.hk hs hypos
  have hsection : lowerModelSectionCoord C cp (lowerModelLift C cp x) = y := by
    change modelLift d.hk (S.f C.p) cp (modelLift d.hk (S.f C.p) (S.f x) y) = y
    rw [h.2, ← hynf]
    exact (modelLift_spec d.hk hs hypos).2.2.2 (hynf.symm ▸ hcp)
  have hheight : lowerModelHeight C (lowerModelLift C cp x) = S.f x := lowerModelLift_height C hρ hcp hx
  have hinv : lowerModelInverse C cp (lowerModelLift C cp x) = x := by
    unfold lowerModelInverse
    change C.flow.flow (cp - lowerModelHeight C (lowerModelLift C cp x))
      (d.χ (lowerModelSectionCoord C cp (lowerModelLift C cp x))) = x
    rw [hheight, hsection, hy, he]
    unfold RelativeGradientFlow.π
    rw [C.flow.add, show S.f x - cp + (cp - S.f x) = 0 by ring, C.flow.flow_zero]
  refine ⟨hinv, ⟨⟨⟨hheight ▸ ?_, h.1⟩, ?_⟩, ?_⟩⟩
  · exact hx.1.1
  · change lowerModelSectionCoord C cp (lowerModelLift C cp x) ∈ lowerModelPatch C ρ
    rwa [hsection, hy]
  · change lowerModelInverse C cp (lowerModelLift C cp x) ∈ lowerModelDomain C cp ρ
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
private theorem lowerModelInverse_right_inv (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hc : cp ∈ Icc C.a C.b) (hcp : S.f C.p < cp)
    {z : Fin 5 → ℝ} (hz : z ∈ lowerModelTarget C cp ρ) :
    lowerModelLift C cp (lowerModelInverse C cp z) = z := by
  let d := lowerChart C
  let y := lowerModelSectionCoord C cp z
  let a := d.χ y
  let T := cp - lowerModelHeight C z
  let x := lowerModelInverse C cp z
  let t := S.f x - cp
  have hzpos : posPart d.hk z ≠ 0 := hz.1.1.2
  have hy : morseNorm 5 y ≤ d.R := (show y ∈ lowerModelPatch C ρ from hz.1.2).1.le.trans hρ
  have ha : S.f a = cp := (d.hnorm y hy).trans (modelLift_spec d.hk hcp hzpos).1
  have hx : x ∈ lowerModelDomain C cp ρ := hz.2
  have ht : S.f (C.flow.flow t x) = cp := C.flow.f_π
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
  have hπ : C.flow.π cp x = a := by change C.flow.flow t x = a; rwa [← hTt]
  have hxf : S.f x = lowerModelHeight C z := by dsimp [T, t] at hTt; linarith
  have hznf : S.f C.p < lowerModelHeight C z := hcp.trans hz.1.1.1
  change modelLift d.hk (S.f C.p) (S.f x) (d.χ.symm (C.flow.π cp x)) = z
  rw [hπ, show a = d.χ y from rfl, d.χ.left_inv (d.hsrc y hy), hxf]
  change modelLift d.hk (S.f C.p) (lowerModelHeight C z) (modelLift d.hk (S.f C.p) cp z) = z
  rw [(lift_preserves_invariants d.hk hcp hzpos).2]
  exact (modelLift_spec d.hk hznf hzpos).2.2.2 hznf

/-- A genuine open partial homeomorphism with the literal native lift as forward map. -/
def lowerModelTubeChart (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hc : cp ∈ Icc C.a C.b) (hcp : S.f C.p < cp) :
    OpenPartialHomeomorph (W U) (Fin 5 → ℝ) where
  toFun := lowerModelLift C cp
  invFun := lowerModelInverse C cp
  source := lowerModelDomain C cp ρ
  target := lowerModelTarget C cp ρ
  map_source' _ hx := (lowerModelLift_inverse_data C hρ hc hcp hx).2
  map_target' _ hz := hz.2
  left_inv' _ hx := (lowerModelLift_inverse_data C hρ hc hcp hx).1
  right_inv' _ hz := lowerModelInverse_right_inv C hρ hc hcp hz
  open_source := isOpen_lowerModelDomain C hρ
  open_target := isOpen_lowerModelTarget C hρ hcp
  continuousOn_toFun := (contMDiffOn_lowerModelLift C hρ hcp).continuousOn
  continuousOn_invFun _ hz := (contMDiffAt_lowerModelInverse C hρ hcp hz.1).continuousAt.continuousWithinAt

omit [T2Space P] in
theorem contMDiffOn_lowerModelInverse (C : NativePair S) {cp ρ : ℝ}
    (hρ : ρ ≤ (lowerChart C).R) (hcp : S.f C.p < cp) :
    ContMDiffOn 𝓘(ℝ, Fin 5 → ℝ) fiveModel ∞ (lowerModelInverse C cp) (lowerModelTarget C cp ρ) :=
  fun _ hz => (contMDiffAt_lowerModelInverse C hρ hcp hz.1).contMDiffWithinAt

end Poincare4D.B2S
