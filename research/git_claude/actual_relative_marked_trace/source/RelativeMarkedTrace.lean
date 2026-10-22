import RelativeMarkedTraceTarget
import SingleCrossingTrace

/-!
# CL-ACTUAL-RELATIVE-MARKED-TRACE: CP1 and CP2

Proves `relativeCollarTarget` and `relativeMarkedTraceTarget` of `RelativeMarkedTraceTarget` (frozen at
`28d722b44`).

* **CP1** (`relativeCollarTarget_holds`). `collarHomeo` is built from the SAME `B.dynamics.flow` and the explicit
  height reparametrization (`collarLift`/`collarDrop`, mutually inverse piecewise-affine bijections of `ℝ`). It sends
  `x ↦ flow x (g x - Λ (g x))`, with inverse `y ↦ flow y (g y - Λ⁻¹ (g y))`. Its laws:
  - the flow value law gives `g (ψ x) = Λ (g x)`;
  - flow additivity gives both inverse laws;
  - `faceProjection` is preserved, so every normal parameter is kept;
  - flow end preservation gives both physical ends;
  - the face law `ψ (B.maps s ℓ b) = b` follows from `Λ ℓ = s` (and `Λ⁻¹ s = ℓ` for the inverse).

  `faceCollar` is the actual open collar
  `BeltTubeDomain D₂ × Ioo lo hi ≃ₜ collarSet`, `(w, τ) ↦ flow (beltTubeMap w) (s - τ)`. Its inverse goes through
  `beltTubeHomeomorph` of the projection to level `s`. `collarSet` is open: it is
  `g⁻¹(Ioo) ∩ faceProjection⁻¹(V)`, where `V` induces the open `beltTubeSet`. At height `s` the collar is the
  literal dome face (`domeLeafTarget_holds`).
* **CP2** (`relativeMarkedTraceTarget_holds`).
  - The EXISTING crossing is obtained from `exists_actual_relative_all_cell_attachment` with `η = r²`, so
    `ℓ = c + b/4 < s`.
  - The band `[c + b/8, (s + c₃)/2]` is regular by the raw `AdjacentGap`. ONE `B` comes from
    `exists_original_morse_framed_band_transport`, together with the framed full tube of `D₂`.
  - `ε = b/16`, and `H = a.trans ψ`. Deep fixing holds because `c - b < ℓ - ε`, and the outgoing face equations come
    from CP1.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.RelativeMarkedTrace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport FramedSphereTransport
open CountableMorseSupplier ActualCommonLevelPair SingleCrossingThickOverlap

/-! ## The collar height reparametrization -/

section Real
variable {ℓ ε s : ℝ}

theorem collarLift_of_le {τ : ℝ} (h : τ ≤ ℓ - ε) : collarLift ℓ ε s τ = τ := by
  unfold collarLift; rw [max_eq_left (by linarith)]; ring

theorem collarDrop_of_le {σ : ℝ} (h : σ ≤ ℓ - ε) : collarDrop ℓ ε s σ = σ := by
  unfold collarDrop; rw [max_eq_left (by linarith)]; ring

theorem collarLift_of_ge {τ : ℝ} (h : ℓ - ε ≤ τ) :
    collarLift ℓ ε s τ = τ + (τ - (ℓ - ε)) * ((s - ℓ) / ε) := by
  unfold collarLift; rw [max_eq_right (by linarith)]

theorem collarDrop_of_ge {σ : ℝ} (h : ℓ - ε ≤ σ) :
    collarDrop ℓ ε s σ = σ - (σ - (ℓ - ε)) * ((s - ℓ) / (s - ℓ + ε)) := by
  unfold collarDrop; rw [max_eq_right (by linarith)]

theorem le_collarLift (hε : 0 < ε) (hs : ℓ < s) (τ : ℝ) : τ ≤ collarLift ℓ ε s τ := by
  unfold collarLift
  have : 0 ≤ max 0 (τ - (ℓ - ε)) * ((s - ℓ) / ε) :=
    mul_nonneg (le_max_left _ _) (div_nonneg (by linarith) hε.le)
  linarith

theorem collarLift_le (hε : 0 < ε) (hs : ℓ < s) {τ : ℝ} (hτ : τ ≤ ℓ) : collarLift ℓ ε s τ ≤ s := by
  rcases le_or_gt τ (ℓ - ε) with h | h
  · rw [collarLift_of_le h]; linarith
  · rw [collarLift_of_ge h.le]
    have hk : 0 ≤ (s - ℓ) / ε := div_nonneg (by linarith) hε.le
    have h1 : (τ - (ℓ - ε)) * ((s - ℓ) / ε) ≤ ε * ((s - ℓ) / ε) :=
      mul_le_mul_of_nonneg_right (by linarith) hk
    rw [mul_div_cancel₀ _ hε.ne'] at h1
    linarith

theorem collarDrop_ge (hε : 0 < ε) (hs : ℓ < s) {σ : ℝ} (hσ : ℓ - ε ≤ σ) : ℓ - ε ≤ collarDrop ℓ ε s σ := by
  rw [collarDrop_of_ge hσ]
  have hd : 0 < s - ℓ + ε := by linarith
  have hk : (s - ℓ) / (s - ℓ + ε) ≤ 1 := (div_le_one hd).2 (by linarith)
  have h1 : (σ - (ℓ - ε)) * ((s - ℓ) / (s - ℓ + ε)) ≤ (σ - (ℓ - ε)) * 1 :=
    mul_le_mul_of_nonneg_left hk (by linarith)
  linarith

theorem collarDrop_le (hε : 0 < ε) (hs : ℓ < s) {σ : ℝ} (hσ : σ ≤ s) : collarDrop ℓ ε s σ ≤ ℓ := by
  rcases le_or_gt σ (ℓ - ε) with h | h
  · rw [collarDrop_of_le h]; linarith
  · rw [collarDrop_of_ge h.le]
    have hd : 0 < s - ℓ + ε := by linarith
    have key : σ - (σ - (ℓ - ε)) * ((s - ℓ) / (s - ℓ + ε)) =
        (ℓ - ε) + (σ - (ℓ - ε)) * (ε / (s - ℓ + ε)) := by field_simp; ring
    rw [key]
    have h1 : (σ - (ℓ - ε)) * (ε / (s - ℓ + ε)) ≤ (s - ℓ + ε) * (ε / (s - ℓ + ε)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le hd.le)
    rw [mul_div_cancel₀ _ hd.ne'] at h1
    linarith

theorem collarDrop_lift (hε : 0 < ε) (hs : ℓ < s) (τ : ℝ) : collarDrop ℓ ε s (collarLift ℓ ε s τ) = τ := by
  rcases le_or_gt τ (ℓ - ε) with h | h
  · rw [collarLift_of_le h, collarDrop_of_le h]
  · have hge := le_collarLift (s := s) hε hs τ
    rw [collarDrop_of_ge (by linarith), collarLift_of_ge h.le]
    have hd : s - ℓ + ε ≠ 0 := by linarith
    field_simp
    ring

theorem collarLift_drop (hε : 0 < ε) (hs : ℓ < s) (σ : ℝ) : collarLift ℓ ε s (collarDrop ℓ ε s σ) = σ := by
  rcases le_or_gt σ (ℓ - ε) with h | h
  · rw [collarDrop_of_le h, collarLift_of_le h]
  · have hge := collarDrop_ge (s := s) hε hs h.le
    rw [collarLift_of_ge hge, collarDrop_of_ge h.le]
    have hd : s - ℓ + ε ≠ 0 := by linarith
    field_simp
    ring

theorem collarLift_ell (hε : 0 < ε) : collarLift ℓ ε s ℓ = s := by
  rw [collarLift_of_ge (by linarith)]
  field_simp
  ring

theorem collarDrop_s (hε : 0 < ε) (hs : ℓ < s) : collarDrop ℓ ε s s = ℓ := by
  rw [collarDrop_of_ge (by linarith)]
  have hd : s - ℓ + ε ≠ 0 := by linarith
  field_simp
  ring

theorem continuous_collarLift : Continuous (collarLift ℓ ε s) := by
  unfold collarLift; fun_prop

theorem continuous_collarDrop : Continuous (collarDrop ℓ ε s) := by
  unfold collarDrop; fun_prop
end Real


/-! ## The relative collar absorption built from the SAME flow of `B` -/

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ} {R : RegularBand U g lo hi}

section Collar
variable (B : SmoothTransportFamily U g hg lo hi R) {ℓ ε s : ℝ}
  (hε : 0 < ε) (hlo : lo < ℓ - ε) (hℓs : ℓ < s) (hshi : s < hi)

omit [T2Space P] in
include hε hlo hℓs hshi in
theorem flow_lift_value (x : CappedCylinder (U:Set P)) (hx : g x ≤ ℓ) :
    g (B.dynamics.flow x (g x - collarLift ℓ ε s (g x))) = collarLift ℓ ε s (g x) := by
  rcases le_or_gt (g x) (ℓ - ε) with h | h
  · rw [collarLift_of_le h, sub_self, B.dynamics.zero]
  · have hl := collarLift_le (s := s) hε hℓs hx
    have hge := le_collarLift (s := s) hε hℓs (g x)
    rw [B.dynamics.value x _ ⟨by linarith, by linarith⟩
      (by rw [sub_sub_cancel]; exact ⟨by linarith, by linarith⟩), sub_sub_cancel]

omit [T2Space P] in
include hε hlo hℓs hshi in
theorem flow_drop_value (y : CappedCylinder (U:Set P)) (hy : g y ≤ s) :
    g (B.dynamics.flow y (g y - collarDrop ℓ ε s (g y))) = collarDrop ℓ ε s (g y) := by
  rcases le_or_gt (g y) (ℓ - ε) with h | h
  · rw [collarDrop_of_le h, sub_self, B.dynamics.zero]
  · have hl := collarDrop_le (s := s) hε hℓs hy
    have hge := collarDrop_ge (s := s) hε hℓs h.le
    rw [B.dynamics.value y _ ⟨by linarith, by linarith⟩
      (by rw [sub_sub_cancel]; exact ⟨by linarith, by linarith⟩), sub_sub_cancel]

/-- The relative collar absorption `{g ≤ ℓ} ≃ₜ {g ≤ s}`: the identity up to `ℓ - ε`, then the SAME flow of `B`
reparametrizing the collar `[ℓ - ε, ℓ]` onto `[ℓ - ε, s]`. -/
def collarHomeo : ({x | g x ≤ ℓ} : Set (CappedCylinder (U:Set P))) ≃ₜ
    ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) where
  toFun x := ⟨B.dynamics.flow x.val (g x.val - collarLift ℓ ε s (g x.val)), by
    show g _ ≤ s
    rw [flow_lift_value B hε hlo hℓs hshi x.val x.2]
    exact collarLift_le hε hℓs x.2⟩
  invFun y := ⟨B.dynamics.flow y.val (g y.val - collarDrop ℓ ε s (g y.val)), by
    show g _ ≤ ℓ
    rw [flow_drop_value B hε hlo hℓs hshi y.val y.2]
    exact collarDrop_le hε hℓs y.2⟩
  left_inv x := by
    apply Subtype.ext
    show B.dynamics.flow (B.dynamics.flow x.val (g x.val - collarLift ℓ ε s (g x.val)))
        (g (B.dynamics.flow x.val (g x.val - collarLift ℓ ε s (g x.val))) -
          collarDrop ℓ ε s (g (B.dynamics.flow x.val (g x.val - collarLift ℓ ε s (g x.val))))) = x.val
    rw [flow_lift_value B hε hlo hℓs hshi x.val x.2, collarDrop_lift hε hℓs, ← B.dynamics.add,
      show collarLift ℓ ε s (g x.val) - g x.val + (g x.val - collarLift ℓ ε s (g x.val)) = 0 by ring,
      B.dynamics.zero]
  right_inv y := by
    apply Subtype.ext
    show B.dynamics.flow (B.dynamics.flow y.val (g y.val - collarDrop ℓ ε s (g y.val)))
        (g (B.dynamics.flow y.val (g y.val - collarDrop ℓ ε s (g y.val))) -
          collarLift ℓ ε s (g (B.dynamics.flow y.val (g y.val - collarDrop ℓ ε s (g y.val))))) = y.val
    rw [flow_drop_value B hε hlo hℓs hshi y.val y.2, collarLift_drop hε hℓs, ← B.dynamics.add,
      show collarDrop ℓ ε s (g y.val) - g y.val + (g y.val - collarDrop ℓ ε s (g y.val)) = 0 by ring,
      B.dynamics.zero]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hfl : Continuous fun q : ℝ × CappedCylinder (U:Set P) => B.dynamics.flow q.2 q.1 :=
      B.dynamics.smooth.continuous
    have hgc : Continuous fun x : ({x | g x ≤ ℓ} : Set (CappedCylinder (U:Set P))) => g x.val :=
      hg.continuous.comp continuous_subtype_val
    exact hfl.comp ((hgc.sub (continuous_collarLift.comp hgc)).prodMk continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hfl : Continuous fun q : ℝ × CappedCylinder (U:Set P) => B.dynamics.flow q.2 q.1 :=
      B.dynamics.smooth.continuous
    have hgc : Continuous fun y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P))) => g y.val :=
      hg.continuous.comp continuous_subtype_val
    exact hfl.comp ((hgc.sub (continuous_collarDrop.comp hgc)).prodMk continuous_subtype_val)

omit [T2Space P] in
theorem collarHomeo_apply (x : ({x | g x ≤ ℓ} : Set (CappedCylinder (U:Set P)))) :
    (collarHomeo B hε hlo hℓs hshi x).val = B.dynamics.flow x.val (g x.val - collarLift ℓ ε s (g x.val)) := rfl

omit [T2Space P] in
theorem collarHomeo_symm_apply (y : ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) :
    ((collarHomeo B hε hlo hℓs hshi).symm y).val =
      B.dynamics.flow y.val (g y.val - collarDrop ℓ ε s (g y.val)) := rfl

omit [T2Space P] in
/-- The face law: the B-transported level-`ℓ` copy of a level-`s` point is carried back onto it. -/
theorem collarHomeo_face (hs : s ∈ Icc lo hi) (hℓ : ℓ ∈ Icc lo hi) (b : FullLevel U g s) :
    (collarHomeo B hε hlo hℓs hshi ⟨(B.maps s hs ℓ hℓ b).val, le_of_eq (B.maps s hs ℓ hℓ b).property⟩).val =
      b.val := by
  have hv : g (B.maps s hs ℓ hℓ b).val = ℓ := (B.maps s hs ℓ hℓ b).property
  rw [collarHomeo_apply]
  show B.dynamics.flow (B.maps s hs ℓ hℓ b).val
    (g (B.maps s hs ℓ hℓ b).val - collarLift ℓ ε s (g (B.maps s hs ℓ hℓ b).val)) = b.val
  rw [hv, collarLift_ell hε, B.apply_flow s hs ℓ hℓ b, ← B.dynamics.add,
    show ℓ - s + (s - ℓ) = 0 by ring, B.dynamics.zero]

omit [T2Space P] in
theorem collarHomeo_symm_face (hs : s ∈ Icc lo hi) (hℓ : ℓ ∈ Icc lo hi) (b : FullLevel U g s) :
    ((collarHomeo B hε hlo hℓs hshi).symm ⟨b.val, le_of_eq b.property⟩).val = (B.maps s hs ℓ hℓ b).val := by
  rw [collarHomeo_symm_apply, B.apply_flow s hs ℓ hℓ b]
  show B.dynamics.flow b.val (g b.val - collarDrop ℓ ε s (g b.val)) = _
  rw [b.property, collarDrop_s hε hℓs]
end Collar


/-! ## The open dome-face collar -/

section OpenCollar
variable (B : SmoothTransportFamily U g hg lo hi R)

omit [T2Space P] in
theorem faceProjection_level {s : ℝ} (hs : s ∈ Icc lo hi) {x : CappedCylinder (U:Set P)}
    (hx : g x ∈ Icc lo hi) : g (faceProjection B s x) = s := by
  unfold faceProjection
  rw [B.dynamics.value x _ hx (by rw [sub_sub_cancel]; exact hs), sub_sub_cancel]

omit [T2Space P] in
theorem continuous_faceProjection (s : ℝ) : Continuous (faceProjection B s) := by
  have hfl : Continuous fun q : ℝ × CappedCylinder (U:Set P) => B.dynamics.flow q.2 q.1 :=
    B.dynamics.smooth.continuous
  exact hfl.comp ((hg.continuous.sub continuous_const).prodMk continuous_id)

variable {c₂ : ℝ} (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
  (hs : c₂+(handleRadius D₂)^2/2 ∈ Icc lo hi)

omit [T2Space P] in
include hs in
theorem collar_value (p : BeltTubeDomain D₂ × Ioo lo hi) :
    g (B.dynamics.flow (beltTubeMap D₂ p.1).val (c₂+(handleRadius D₂)^2/2 - p.2)) = p.2 := by
  have hb : g (beltTubeMap D₂ p.1).val = c₂+(handleRadius D₂)^2/2 := (beltTubeMap D₂ p.1).property
  rw [B.dynamics.value _ _ (by rw [hb]; exact hs) (by rw [hb, sub_sub_cancel]; exact Ioo_subset_Icc_self p.2.2),
    hb, sub_sub_cancel]

omit [T2Space P] in
include hs in
theorem collar_projection (p : BeltTubeDomain D₂ × Ioo lo hi) :
    faceProjection B (c₂+(handleRadius D₂)^2/2)
        (B.dynamics.flow (beltTubeMap D₂ p.1).val (c₂+(handleRadius D₂)^2/2 - p.2)) =
      (beltTubeMap D₂ p.1).val := by
  unfold faceProjection
  rw [collar_value B D₂ hs p, ← B.dynamics.add,
    show (p.2 : ℝ) - (c₂+(handleRadius D₂)^2/2) + (c₂+(handleRadius D₂)^2/2 - p.2) = 0 by ring,
    B.dynamics.zero]

/-- The open collar set around the dome face. -/
def collarSet : Set (CappedCylinder (U:Set P)) :=
  {x | g x ∈ Ioo lo hi ∧ ∃ w : BeltTubeDomain D₂,
    (beltTubeMap D₂ w).val = faceProjection B (c₂+(handleRadius D₂)^2/2) x}

omit [T2Space P] in
include hs in
theorem collarSet_eq {V : Set (CappedCylinder (U:Set P))} (hV : Subtype.val ⁻¹' V = beltTubeSet D₂) :
    collarSet B D₂ = g ⁻¹' Ioo lo hi ∩ faceProjection B (c₂+(handleRadius D₂)^2/2) ⁻¹' V := by
  ext x
  constructor
  · rintro ⟨hx, w, hw⟩
    refine ⟨hx, ?_⟩
    show faceProjection B _ x ∈ V
    rw [← hw]
    have : beltTubeMap D₂ w ∈ beltTubeSet D₂ := beltTubeMap_mem D₂ w
    rw [← hV] at this
    exact this
  · rintro ⟨hx, hxV⟩
    refine ⟨hx, ?_⟩
    let z : BeltLevel D₂ := ⟨faceProjection B _ x, faceProjection_level B hs (Ioo_subset_Icc_self hx)⟩
    have hz : z ∈ beltTubeSet D₂ := by rw [← hV]; exact hxV
    exact ⟨(beltTubeHomeomorph D₂).symm ⟨z, hz⟩,
      congrArg (fun q : beltTubeSet D₂ => q.val.val) ((beltTubeHomeomorph D₂).apply_symm_apply ⟨z, hz⟩)⟩

omit [T2Space P] in
include hs in
theorem isOpen_collarSet : IsOpen (collarSet B D₂) := by
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.1 (isOpen_beltTubeSet D₂)
  rw [collarSet_eq B D₂ hs hV]
  exact (isOpen_Ioo.preimage hg.continuous).inter (hVo.preimage (continuous_faceProjection B _))

omit [T2Space P] in
include hs in
theorem collar_mem (p : BeltTubeDomain D₂ × Ioo lo hi) :
    B.dynamics.flow (beltTubeMap D₂ p.1).val (c₂+(handleRadius D₂)^2/2 - p.2) ∈ collarSet B D₂ := by
  refine ⟨?_, p.1, (collar_projection B D₂ hs p).symm⟩
  show g _ ∈ Ioo lo hi
  rw [collar_value B D₂ hs p]
  exact p.2.2

/-- The level-`s` belt-tube point read off a collar point along the SAME flow. -/
def collarInvBelt (x : collarSet B D₂) : beltTubeSet D₂ :=
  ⟨⟨faceProjection B (c₂+(handleRadius D₂)^2/2) x.val,
      faceProjection_level B hs (Ioo_subset_Icc_self x.2.1)⟩, by
    obtain ⟨w, hw⟩ := x.2.2
    have h : (⟨faceProjection B (c₂+(handleRadius D₂)^2/2) x.val,
        faceProjection_level B hs (Ioo_subset_Icc_self x.2.1)⟩ : BeltLevel D₂) = beltTubeMap D₂ w :=
      Subtype.ext hw.symm
    rw [h]
    exact beltTubeMap_mem D₂ w⟩

/-- The actual open collar homeomorphism of the dome face. -/
def faceCollar : (BeltTubeDomain D₂ × Ioo lo hi) ≃ₜ collarSet B D₂ where
  toFun p := ⟨B.dynamics.flow (beltTubeMap D₂ p.1).val (c₂+(handleRadius D₂)^2/2 - p.2), collar_mem B D₂ hs p⟩
  invFun x := ((beltTubeHomeomorph D₂).symm (collarInvBelt B D₂ hs x), ⟨g x.val, x.2.1⟩)
  left_inv p := by
    refine Prod.ext ?_ (Subtype.ext (collar_value B D₂ hs p))
    have h : collarInvBelt B D₂ hs ⟨_, collar_mem B D₂ hs p⟩ = beltTubeHomeomorph D₂ p.1 :=
      Subtype.ext (Subtype.ext (collar_projection B D₂ hs p))
    show (beltTubeHomeomorph D₂).symm (collarInvBelt B D₂ hs _) = p.1
    rw [h, Homeomorph.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    have h1 : (beltTubeMap D₂ ((beltTubeHomeomorph D₂).symm (collarInvBelt B D₂ hs x))).val =
        faceProjection B (c₂+(handleRadius D₂)^2/2) x.val :=
      congrArg (fun q : beltTubeSet D₂ => q.val.val)
        ((beltTubeHomeomorph D₂).apply_symm_apply (collarInvBelt B D₂ hs x))
    show B.dynamics.flow (beltTubeMap D₂ ((beltTubeHomeomorph D₂).symm (collarInvBelt B D₂ hs x))).val
      (c₂+(handleRadius D₂)^2/2 - g x.val) = x.val
    rw [h1]
    unfold faceProjection
    rw [← B.dynamics.add, show c₂+(handleRadius D₂)^2/2 - g x.val + (g x.val - (c₂+(handleRadius D₂)^2/2)) = 0 by
      ring, B.dynamics.zero]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hfl : Continuous fun q : ℝ × CappedCylinder (U:Set P) => B.dynamics.flow q.2 q.1 :=
      B.dynamics.smooth.continuous
    have hb : Continuous fun p : BeltTubeDomain D₂ × Ioo lo hi => (beltTubeMap D₂ p.1).val :=
      continuous_subtype_val.comp (continuous_subtype_val.comp
        ((continuous_beltTubeMapToSet D₂).comp continuous_fst))
    exact hfl.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).prodMk hb)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine (beltTubeHomeomorph D₂).symm.continuous.comp ?_
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact (continuous_faceProjection B _).comp continuous_subtype_val
    · exact (hg.continuous.comp continuous_subtype_val).subtype_mk _

end OpenCollar


/-! ## CP1 -/

section CP1
variable (B : SmoothTransportFamily U g hg lo hi R) {c₂ : ℝ} (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)

omit [T2Space P] in
theorem collarLaws_holds {ℓ ε : ℝ} (hs : c₂+(handleRadius D₂)^2/2 ∈ Icc lo hi) (hℓ : ℓ ∈ Icc lo hi)
    (hε : 0 < ε) (hlo : lo < ℓ - ε) (hℓs : ℓ < c₂+(handleRadius D₂)^2/2)
    (hshi : c₂+(handleRadius D₂)^2/2 < hi) :
    CollarLaws D₂ B ℓ ε hs hℓ (collarHomeo B hε hlo hℓs hshi) := by
  refine ⟨collarHomeo_apply B hε hlo hℓs hshi, fun x => flow_lift_value B hε hlo hℓs hshi x.val x.2,
    collarHomeo_symm_apply B hε hlo hℓs hshi, ?_, ?_, ?_, ?_, ?_,
    fun w => collarHomeo_face B hε hlo hℓs hshi hs hℓ (beltTubeMap D₂ w),
    fun w => collarHomeo_symm_face B hε hlo hℓs hshi hs hℓ (beltTubeMap D₂ w)⟩
  · intro x hx
    rw [collarHomeo_apply, collarLift_of_le hx, sub_self, B.dynamics.zero]
  · intro y hy
    rw [collarHomeo_symm_apply, collarDrop_of_le hy, sub_self, B.dynamics.zero]
  · intro x _
    unfold faceProjection
    rw [collarHomeo_apply, flow_lift_value B hε hlo hℓs hshi x.val x.2, ← B.dynamics.add]
    congr 1
    ring
  · intro x
    rw [collarHomeo_apply]
    exact B.dynamics.ends x.val _
  · intro y
    rw [collarHomeo_symm_apply]
    exact B.dynamics.ends y.val _

omit [T2Space P] in
theorem openFaceCollar_holds (hs' : c₂+(handleRadius D₂)^2/2 ∈ Ioo lo hi) : OpenFaceCollar D₂ B hs' := by
  have hs := Ioo_subset_Icc_self hs'
  obtain ⟨-, -, -, -, -, -, -, -, hbelt, -, -⟩ := domeLeafTarget_holds D₂
  refine ⟨collarSet B D₂, isOpen_collarSet B D₂ hs, faceCollar B D₂ hs, fun p => rfl,
    fun p => collar_value B D₂ hs p, fun x => ⟨?_, rfl⟩, fun w => ?_⟩
  · exact congrArg (fun q : beltTubeSet D₂ => q.val.val)
      ((beltTubeHomeomorph D₂).apply_symm_apply (collarInvBelt B D₂ hs x))
  · show B.dynamics.flow (beltTubeMap D₂ w).val
        (c₂+(handleRadius D₂)^2/2 - (c₂+(handleRadius D₂)^2/2)) = _
    rw [sub_self, B.dynamics.zero]
    exact (hbelt w).symm

omit [T2Space P] in
/-- **CP1.** -/
theorem relativeCollarTarget_holds :
    relativeCollarTarget (U := U) (g := g) (hg := hg) (R := R) (c₂ := c₂) := by
  intro D₂ B ℓ ε hs hℓ hε hlo hℓs hshi
  exact ⟨⟨collarHomeo B hε hlo hℓs hshi, collarLaws_holds B D₂ hs hℓ hε hlo hℓs hshi⟩,
    openFaceCollar_holds B D₂ _⟩
end CP1


/-! ## CP2: the relative marked trace over the EXISTING whole crossing -/

section CP2
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment
variable {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- **CP2.** -/
theorem relativeMarkedTraceTarget_holds :
    relativeMarkedTraceTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c hc c₃ D₂ G hdome
  have hr := beltNormalRadius_pos D₂
  have hbot : ∀ x : P, g (bottom (U:Set P) x) = f₀ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq A₀) x
  have htop : ∀ x : U, g (top (U:Set P) x) = f₁ x := fun x =>
    congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq A₀) x
  obtain ⟨ρ, hρ, hρη, A, E, e, hevalue, -, -, -, -, hdeep, a, ha, -, halowerfix, hacell, -⟩ :=
    exists_actual_relative_all_cell_attachment F hends c hc ((handleRadius D₂)^2) (by positivity)
      A₀.smooth A₀.sublevels hbot htop
  have hb := A.positive
  have hbη : A.b ≤ (handleRadius D₂)^2 := A.small.trans hρη
  have hℓs : c + A.b/4 < c+(handleRadius D₂)^2/2 := by nlinarith
  have hε : (0:ℝ) < A.b/16 := by positivity
  have hlo : c + A.b/8 < c + A.b/4 - A.b/16 := by linarith
  have hshi : c+(handleRadius D₂)^2/2 < (c+(handleRadius D₂)^2/2 + c₃)/2 := by linarith
  have hsub : Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) ⊆ Ioo c c₃ :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg : ∀ x, g x ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x :=
    fun x hx => G.native x (hsub hx)
  have hB : ∀ x : P, f₀ x ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x :=
    fun x hx => G.bottomEnd x (hsub hx)
  have hT : ∀ x : U, f₁ x ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x :=
    fun x hx => G.topEnd x (hsub hx)
  obtain ⟨B, hbelt, -⟩ := exists_original_morse_framed_band_transport A₀ hreg hB hT
  have hs : c+(handleRadius D₂)^2/2 ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) :=
    ⟨by linarith, hshi.le⟩
  have hℓ : c + A.b/4 ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) := ⟨by linarith, by linarith⟩
  have hhi : (c+(handleRadius D₂)^2/2 + c₃)/2 ∈ Icc (c + A.b/8) ((c+(handleRadius D₂)^2/2 + c₃)/2) :=
    ⟨by linarith, le_rfl⟩
  obtain ⟨-, -, -, hfix, -, -, hends', -, hface, hface'⟩ := collarLaws_holds B D₂ hs hℓ hε hlo hℓs hshi
  obtain ⟨-, -, -, -, -, -, -, -, hdome', -, -⟩ := domeLeafTarget_holds D₂
  refine ⟨ρ, A, E, e, a, hρ, hevalue, hdeep, ha, halowerfix, hacell, hℓs, _, _, _, B, A.b/16, hs, hℓ, hhi,
    hε, hlo, hshi, hsub, by linarith, hbelt c D₂ hs _ hhi, openFaceCollar_holds B D₂ _,
    collarHomeo B hε hlo hℓs hshi, a.trans (collarHomeo B hε hlo hℓs hshi),
    collarLaws_holds B D₂ hs hℓ hε hlo hℓs hshi, fun z => rfl, ?_, ?_, ?_, ?_, fun w => hdome' w,
    fun z => hends' (a z)⟩
  · intro x hx
    have h1 := halowerfix x hx
    show (collarHomeo B hε hlo hℓs hshi (a (A.cut.lowerCopy x))).val = x.val
    rw [hfix _ (by rw [h1]; linarith), h1]
  · intro q
    show (collarHomeo B hε hlo hℓs hshi (a (A.cut.cellCopy q))).val = _
    rw [show a (A.cut.cellCopy q) = e ⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩ from Subtype.ext (hacell q)]
  · intro w
    show collarHomeo B hε hlo hℓs hshi (a (a.symm _)) = _
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (hface w)
  · intro w
    show a.symm ((collarHomeo B hε hlo hℓs hshi).symm _) = _
    congr 1
    exact Subtype.ext (hface' w)
end CP2

end Poincare4D.RelativeMarkedTrace

#print axioms Poincare4D.RelativeMarkedTrace.relativeCollarTarget_holds
#print axioms Poincare4D.RelativeMarkedTrace.relativeMarkedTraceTarget_holds
