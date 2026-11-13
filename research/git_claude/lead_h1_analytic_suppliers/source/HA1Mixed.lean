import HTCollar

/-!
# HA1Mixed — the `mixed` placement of the frozen `HandleSiteR2` is UNINHABITED

`HandleSiteR2.core` is a smooth map on the WHOLE of `Disk k = ℝ^k` into the manifold with boundary
`W U`.  For a mixed site the face point `0` goes to `V_s`, so the physical height `h ∘ core : ℝ^k → ℝ`
has an interior extremum at `0` (`0 ≤ h ≤ 1` on `W U`); its derivative vanishes there, hence
`d core (e₀)` is tangent to `V_s`, contradicting `face_transverse`.

Consequences (all PROVED here): no mixed site exists; the mixed case of the one-core tubular
supplier is vacuous.  This is a statement about the FROZEN definition, not about Freedman's
mixed handles: a corrected definition (core smooth on the half-space only) is not covered.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable (U) in
/-- The projection of the capped cylinder to `P`. -/
def haPi (w : W U) : P := w.val.1

variable (U) in
/-- The physical height of the capped cylinder (`0` on `V`, `1` on `V'`). -/
def haHeight (w : W U) : ℝ := (w.val.2 : ℝ)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem haPi_smooth : ContMDiff nativeModel 𝓘(ℝ,Euclidean4) ∞ (haPi U) :=
  contMDiff_fst.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U))

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem haHeight_smooth : ContMDiff nativeModel 𝓘(ℝ) ∞ (haHeight U) :=
  contMDiff_subtypeVal_Icc.comp
    (contMDiff_snd.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U)))

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem ha_bottom_smooth : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ (bottom (U : Set P)) := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
  exact contMDiff_id.prodMk contMDiff_const

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem ha_top_smooth :
    ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ (fun x : U => top (U : Set P) x) := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
  exact (contMDiff_subtype_val (U := U)).prodMk contMDiff_const

/-- A linear functional on a line that takes the value `1` is injective. -/
theorem ha_line_functional_injective (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    (X : EuclideanSpace ℝ (Fin 1)) (hX : L X = 1) (u : EuclideanSpace ℝ (Fin 1))
    (h : L u = 0) : u = 0 := by
  have hne : X ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hX
    exact zero_ne_one hX
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' X hne).mp hfin u
  rw [← hc, map_smul, hX] at h
  have hc0 : c = 0 := by simpa [smul_eq_mul] using h
  rw [← hc, hc0, zero_smul]

/-- The coordinate of the interval has injective derivative (also at the two end points). -/
theorem ha_Icc_mfderiv_injective (t : unitInterval) (u : TangentSpace (𝓡∂ 1) t)
    (h : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t u = 0) : u = 0 :=
  ha_line_functional_injective
    (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t) _
    (mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := 1) t) u h

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- A tangent vector of `W U` is determined by its `P`-part and its height part. -/
theorem ha_tangent_eq_zero (w : W U) (v : TangentSpace nativeModel w)
    (h1 : mfderiv nativeModel 𝓘(ℝ,Euclidean4) (haPi U) w v = 0)
    (h2 : mfderiv nativeModel 𝓘(ℝ) (haHeight U) w v = 0) : v = 0 := by
  have hsrc : w ∈ (openSubtypePartialDiffeomorph nativeModel
      (CappedBoundary.cappedOpen U) ⟨w⟩).source := by
    rw [openSubtypePartialDiffeomorph_source]; exact mem_univ _
  obtain ⟨M, hM⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U) ⟨w⟩)
    (by simp) hsrc
  have hval : MDifferentiableAt nativeModel nativeModel
      (Subtype.val : W U → P × unitInterval) w :=
    (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U) (n := ∞)).mdifferentiableAt (by simp)
  have hMv : (M v : TangentSpace nativeModel w.val) =
      mfderiv nativeModel nativeModel (Subtype.val : W U → P × unitInterval) w v := by
    exact DFunLike.congr_fun hM v
  have hfst : (mfderiv nativeModel nativeModel (Subtype.val : W U → P × unitInterval) w v).1 = 0 := by
    have hc := mfderiv_comp w (mdifferentiableAt_fst (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1)
      (x := w.val)) hval
    have := congrArg (fun A : TangentSpace nativeModel w →L[ℝ] Euclidean4 => A v) hc
    simp only [mfderiv_fst] at this
    exact this.symm.trans h1
  have hsnd : (mfderiv nativeModel nativeModel (Subtype.val : W U → P × unitInterval) w v).2 = 0 := by
    apply ha_Icc_mfderiv_injective w.val.2
    have hc1 := mfderiv_comp w (mdifferentiableAt_snd (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1)
      (x := w.val)) hval
    have hc2 := mfderiv_comp w
      ((contMDiff_subtypeVal_Icc (x := (0:ℝ)) (y := 1) (n := ∞)).mdifferentiableAt (by simp)
        (x := w.val.2))
      ((mdifferentiableAt_snd (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1) (x := w.val)).comp w hval)
    have h3 := congrArg (fun A : TangentSpace nativeModel w →L[ℝ] ℝ => A v) hc2
    have h4 := congrArg (fun A : TangentSpace nativeModel w →L[ℝ] EuclideanSpace ℝ (Fin 1) => A v) hc1
    simp only [mfderiv_snd] at h4
    change mfderiv nativeModel 𝓘(ℝ) (haHeight U) w v = _ at h3
    rw [h2] at h3
    change (0:ℝ) = mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) w.val.2
      (mfderiv nativeModel (𝓡∂ 1) (Prod.snd ∘ (Subtype.val : W U → P × unitInterval)) w v) at h3
    exact (h3.trans (congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) w.val.2)
      h4)).symm
  have hz : M v = 0 := by
    rw [hMv]; exact Prod.ext hfst hsnd
  let M' : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (Euclidean4 × EuclideanSpace ℝ (Fin 1)) := M
  exact M'.map_eq_zero_iff.mp hz

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Height-horizontal vectors at a bottom point are tangent to the bottom. -/
theorem ha_bottom_range (q : P) (w : W U) (hq : bottom (U : Set P) q = w)
    (v : TangentSpace nativeModel w)
    (hv : mfderiv nativeModel 𝓘(ℝ) (haHeight U) w v = 0) :
    (v : Euclidean4 × EuclideanSpace ℝ (Fin 1)) ∈
      range (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (bottom (U : Set P)) q) := by
  subst hq
  have hb : MDifferentiableAt 𝓘(ℝ,Euclidean4) nativeModel (bottom (U : Set P)) q :=
    (ha_bottom_smooth (U := U)).mdifferentiableAt (by simp)
  have hπ : MDifferentiableAt nativeModel 𝓘(ℝ,Euclidean4) (haPi U) (bottom (U : Set P) q) :=
    (haPi_smooth (U := U)).mdifferentiableAt (by simp)
  have hh : MDifferentiableAt nativeModel 𝓘(ℝ) (haHeight U) (bottom (U : Set P) q) :=
    (haHeight_smooth (U := U)).mdifferentiableAt (by simp)
  let u : TangentSpace 𝓘(ℝ,Euclidean4) q :=
    mfderiv nativeModel 𝓘(ℝ,Euclidean4) (haPi U) (bottom (U : Set P) q) v
  refine ⟨u, ?_⟩
  have h1 : mfderiv nativeModel 𝓘(ℝ,Euclidean4) (haPi U) (bottom (U : Set P) q)
      (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (bottom (U : Set P)) q u) = u := by
    have hc := mfderiv_comp q hπ hb
    have hid : haPi U ∘ bottom (U : Set P) = id := rfl
    rw [hid, mfderiv_id] at hc
    exact (DFunLike.congr_fun hc u).symm
  have h2 : mfderiv nativeModel 𝓘(ℝ) (haHeight U) (bottom (U : Set P) q)
      (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (bottom (U : Set P)) q u) = 0 := by
    have hc := mfderiv_comp q hh hb
    have hconst : haHeight U ∘ bottom (U : Set P) = fun _ => (0 : ℝ) := rfl
    rw [hconst, mfderiv_const] at hc
    exact (DFunLike.congr_fun hc u).symm
  have hzero := ha_tangent_eq_zero (bottom (U : Set P) q)
    (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (bottom (U : Set P)) q u - v)
    (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, hv, sub_self])
  exact sub_eq_zero.mp hzero

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Height-horizontal vectors at a top point are tangent to the top. -/
theorem ha_top_range (q : U) (w : W U) (hq : top (U : Set P) q = w)
    (v : TangentSpace nativeModel w)
    (hv : mfderiv nativeModel 𝓘(ℝ) (haHeight U) w v = 0) :
    (v : Euclidean4 × EuclideanSpace ℝ (Fin 1)) ∈
      range (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (fun x : U => top (U : Set P) x) q) := by
  subst hq
  have hb : MDifferentiableAt 𝓘(ℝ,Euclidean4) nativeModel (fun x : U => top (U : Set P) x) q :=
    (ha_top_smooth (U := U)).mdifferentiableAt (by simp)
  have hπ : MDifferentiableAt nativeModel 𝓘(ℝ,Euclidean4) (haPi U) (top (U : Set P) q) :=
    (haPi_smooth (U := U)).mdifferentiableAt (by simp)
  have hh : MDifferentiableAt nativeModel 𝓘(ℝ) (haHeight U) (top (U : Set P) q) :=
    (haHeight_smooth (U := U)).mdifferentiableAt (by simp)
  have hsrc : q ∈ (openSubtypePartialDiffeomorph 𝓘(ℝ,Euclidean4) U ⟨q⟩).source := by
    rw [openSubtypePartialDiffeomorph_source]; exact mem_univ _
  obtain ⟨M, hM⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    (openSubtypePartialDiffeomorph 𝓘(ℝ,Euclidean4) U ⟨q⟩) (by simp) hsrc
  let u : TangentSpace 𝓘(ℝ,Euclidean4) q :=
    M.symm (mfderiv nativeModel 𝓘(ℝ,Euclidean4) (haPi U) (top (U : Set P) q) v)
  have hMu : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) (Subtype.val : U → P) q u =
      mfderiv nativeModel 𝓘(ℝ,Euclidean4) (haPi U) (top (U : Set P) q) v :=
    (DFunLike.congr_fun hM u).symm.trans (M.apply_symm_apply _)
  refine ⟨u, ?_⟩
  have h1 : mfderiv nativeModel 𝓘(ℝ,Euclidean4) (haPi U) (top (U : Set P) q)
      (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (fun x : U => top (U : Set P) x) q u) =
      mfderiv nativeModel 𝓘(ℝ,Euclidean4) (haPi U) (top (U : Set P) q) v := by
    have hc := mfderiv_comp q hπ hb
    have hid : haPi U ∘ (fun x : U => top (U : Set P) x) = (Subtype.val : U → P) := rfl
    rw [hid] at hc
    exact (DFunLike.congr_fun hc u).symm.trans hMu
  have h2 : mfderiv nativeModel 𝓘(ℝ) (haHeight U) (top (U : Set P) q)
      (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (fun x : U => top (U : Set P) x) q u) = 0 := by
    have hc := mfderiv_comp q hh hb
    have hconst : haHeight U ∘ (fun x : U => top (U : Set P) x) = fun _ => (1 : ℝ) := rfl
    rw [hconst, mfderiv_const] at hc
    exact (DFunLike.congr_fun hc u).symm
  have hzero := ha_tangent_eq_zero (top (U : Set P) q)
    (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (fun x : U => top (U : Set P) x) q u - v)
    (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, hv, sub_self])
  exact sub_eq_zero.mp hzero

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- At a point of the whole disk `ℝ^k` that the core sends into `V ∪ V'`, the derivative of the
core is height-horizontal: the height has an interior extremum there. -/
theorem ha_core_height_deriv_zero {k : ℕ} (core : Disk k → W U)
    (hcore : ContMDiff 𝓘(ℝ, Disk k) nativeModel ∞ core) (x : Disk k) (s : Side)
    (hx : core x ∈ sideSet U s) (e : Disk k) :
    mfderiv nativeModel 𝓘(ℝ) (haHeight U) (core x)
      (mfderiv 𝓘(ℝ, Disk k) nativeModel core x e) = 0 := by
  have hg : ContMDiff 𝓘(ℝ, Disk k) 𝓘(ℝ) ∞ (haHeight U ∘ core) := haHeight_smooth.comp hcore
  have hc := mfderiv_comp x ((haHeight_smooth (U := U)).mdifferentiableAt (by simp)
    (x := core x)) (hcore.mdifferentiableAt (by simp))
  have hz : fderiv ℝ (haHeight U ∘ core) x = 0 := by
    cases s with
    | bottom =>
        obtain ⟨q, hq⟩ := hx
        have h0 : (haHeight U ∘ core) x = 0 := by
          change haHeight U (core x) = 0
          rw [← hq]; rfl
        have hmin : IsLocalMin (haHeight U ∘ core) x :=
          Filter.Eventually.of_forall fun y => by
            rw [h0]; exact (core y).val.2.2.1
        exact hmin.fderiv_eq_zero
    | top =>
        obtain ⟨q, hq⟩ := hx
        have h1 : (haHeight U ∘ core) x = 1 := by
          change haHeight U (core x) = 1
          rw [← hq]; rfl
        have hmax : IsLocalMax (haHeight U ∘ core) x :=
          Filter.Eventually.of_forall fun y => by
            rw [h1]; exact (core y).val.2.2.2
        exact hmax.fderiv_eq_zero
  have hm : mfderiv 𝓘(ℝ, Disk k) 𝓘(ℝ) (haHeight U ∘ core) x = 0 := by
    rw [mfderiv_eq_fderiv]; exact hz
  rw [hm] at hc
  exact (DFunLike.congr_fun hc e).symm

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- **The mixed placement of the frozen `HandleSiteR2` is uninhabited.** -/
theorem HandleSiteR2.placement_ne_mixed {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) (s : Side) : S.placement ≠ .mixed s := by
  intro hp
  have hk : 0 < S.k := S.one_le
  have hft : FaceTransverse (.mixed s) S.core := hp ▸ S.face_transverse
  have hst : CoreStratum (.mixed s) S.core := hp ▸ S.in_stratum
  have h0 : (0 : Disk S.k) ∈ coreFace (.mixed s) S.k :=
    ⟨mem_closedBall_self zero_le_one, by simp [fc]⟩
  have hside : S.core 0 ∈ sideSet U s := hst.2 ⟨0, h0, rfl⟩
  have hv := ha_core_height_deriv_zero S.core S.smooth 0 s hside
    (EuclideanSpace.single ⟨0, hk⟩ 1)
  have hnt : NotTangent s (mfderiv 𝓘(ℝ, Disk S.k) nativeModel S.core 0
      (EuclideanSpace.single ⟨0, hk⟩ 1)) (S.core 0) := hft 0 h0 hk
  cases s with
  | bottom =>
      obtain ⟨q, hq⟩ := hside
      exact hnt q hq (ha_bottom_range q _ hq _ hv)
  | top =>
      obtain ⟨q, hq⟩ := hside
      exact hnt q hq (ha_top_range q _ hq _ hv)

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Every site is interior or a half-handle. -/
theorem HandleSiteR2.placement_cases {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) :
    S.placement = .interior ∨ ∃ s, S.placement = .half s := by
  cases hp : S.placement with
  | interior => exact Or.inl rfl
  | half s => exact Or.inr ⟨s, rfl⟩
  | mixed s => exact absurd hp (S.placement_ne_mixed s)

variable (U) in
/-- The one-core tubular supplier restricted to the two INHABITED placements. -/
def ha_oneCoreTubularNonMixed : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (S : HandleSiteR2 X N .attach)
    (V : Set (W U)), CollarData X N (fun _ : Fin 1 => S) V →
      (S.placement = .interior ∨ ∃ s, S.placement = .half s) → Nonempty (HTLocalTube S V)

/-- The frozen one-core target is EQUIVALENT to its interior + half cases: the mixed
(corner) case is vacuous for the frozen site definition. -/
theorem ht_oneCoreTubularTarget_iff_nonMixed :
    ht_oneCoreTubularTarget U ↔ ha_oneCoreTubularNonMixed U :=
  ⟨fun h X N S V C _ => h X N S V C, fun h X N S V C => h X N S V C S.placement_cases⟩

end Poincare4D.H1.Handle
