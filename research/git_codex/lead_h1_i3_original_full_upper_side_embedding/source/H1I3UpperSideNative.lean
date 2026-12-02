import H1I3OriginalFullLowerEmbedding

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3UpperSide
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]

/-- The bottom has the whole base, and the top has exactly the open cap base. -/
abbrev sideBase (U : Opens P) : Side → Opens P
  | .bottom => ⊤
  | .top => U

def sideIn (U : Opens P) (s : Side) : sideBase U s → W U := by
  cases s
  · exact fun x => bottom (U : Set P) x.val
  · exact fun x => top (U : Set P) x

theorem sideIn_mem (U : Opens P) (s : Side) (x : sideBase U s) :
    sideIn U s x ∈ sideSet U s := by
  cases s
  · exact ⟨x.val,rfl⟩
  · exact ⟨x,rfl⟩

theorem sideIn_base (U : Opens P) (s : Side) (x : sideBase U s) :
    haPi U (sideIn U s x) = x.val := by
  cases s <;> rfl

def sideRead {U : Opens P} {s : Side} (w : W U) (hw : w ∈ sideSet U s) : sideBase U s :=
  ⟨haPi U w, by
    cases s with
    | bottom => exact mem_univ _
    | top =>
      obtain ⟨v,rfl⟩ := hw
      exact v.property⟩

theorem sideIn_read {U : Opens P} {s : Side} (w : W U) (hw : w ∈ sideSet U s) :
    sideIn U s (sideRead w hw) = w := by
  apply sideDepth_injective_base s
  · exact sideIn_base U s _
  · exact ((sideDepth_zero_iff s _).mpr (sideIn_mem U s _)).trans
      (((sideDepth_zero_iff s _).mpr hw).symm)

theorem sideIn_injective (U : Opens P) (s : Side) : Injective (sideIn U s) := by
  intro x y h
  exact Subtype.ext ((sideIn_base U s x).symm.trans ((congrArg (haPi U) h).trans (sideIn_base U s y)))

theorem sideIn_smooth (U : Opens P) (s : Side) :
    ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ (sideIn U s) := by
  cases s
  · have h : ContMDiff 𝓘(ℝ,Euclidean4) (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) ∞
        (fun x : sideBase U .bottom => (x.val,(0 : ℝ))) :=
      contMDiff_subtype_val.prodMk contMDiff_const
    have hc := (haIb_smooth (U := U)).comp_contMDiff h
      (fun _ => ⟨mem_univ _,le_rfl,by norm_num⟩)
    simpa only [Function.comp_def,haIb_zero,sideIn] using hc
  · have h : ContMDiff 𝓘(ℝ,Euclidean4) (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) ∞
        (fun x : U => (x,(0 : ℝ))) := contMDiff_id.prodMk contMDiff_const
    have hc := (haIt_smooth (U := U)).comp_contMDiff h
      (fun _ => ⟨mem_univ _,le_rfl,zero_le_one⟩)
    have htop : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ (fun x : U => top (U : Set P) x) := by
      simpa only [Function.comp_def,haIt_zero] using hc
    exact htop

theorem sideIn_continuous (U : Opens P) (s : Side) : Continuous (sideIn U s) :=
  (sideIn_smooth U s).continuous

def fourCoordinates : Euclidean4 ≃L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean4])

abbrev sideModel := (𝓘(ℝ,Euclidean4)).transContinuousLinearEquiv fourCoordinates

instance sideModel_boundaryless : sideModel.Boundaryless where
  range_eq_univ := by
    rw [sideModel,ModelWithCorners.transContinuousLinearEquiv_range,
      ModelWithCorners.range_eq_univ,image_univ,fourCoordinates.surjective.range_eq]

instance sideModel_manifold (U : Opens P) (s : Side) :
    IsManifold sideModel ∞ (sideBase U s) := by
  dsimp [sideModel]
  infer_instance

theorem sideIn_model_smooth (U : Opens P) (s : Side) :
    ContMDiff sideModel nativeModel ∞ (sideIn U s) := by
  simpa only [sideModel,ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left]
    using sideIn_smooth U s

theorem side_curve_smooth {U : Opens P} {s : Side} (g : ℝ → sideBase U s) {V : Set ℝ}
    (hg : ContMDiffOn 𝓘(ℝ) nativeModel ∞ (sideIn U s ∘ g) V) :
    ContMDiffOn 𝓘(ℝ) sideModel ∞ g V := by
  have hbase : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ,Euclidean4) ∞ (Subtype.val ∘ g) V := by
    convert haPi_smooth.comp_contMDiffOn hg using 1
    funext t
    exact (sideIn_base U s (g t)).symm
  have h : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ,Euclidean4) ∞ g V := by
    intro t ht
    have hh := hbase t ht
    rw [contMDiffWithinAt_iff_target] at hh ⊢
    exact ⟨IsInducing.subtypeVal.tendsto_nhds_iff.mpr hh.1,hh.2⟩
  simpa only [sideModel,ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right] using h

theorem side_curve_regular {U : Opens P} {s : Side} (g : ℝ → sideBase U s) {V : Set ℝ}
    (hV : IsOpen V) (hs : ContMDiffOn 𝓘(ℝ) nativeModel ∞ (sideIn U s ∘ g) V)
    {t : ℝ} (ht : t ∈ V) (hr : mfderiv 𝓘(ℝ) nativeModel (sideIn U s ∘ g) t 1 ≠ 0) :
    mfderiv 𝓘(ℝ) sideModel g t 1 ≠ 0 := by
  have h₁ := (side_curve_smooth g hs).contMDiffAt (hV.mem_nhds ht)
  have h₂ := (sideIn_model_smooth U s).contMDiffAt (x := g t)
  intro hz
  apply hr
  rw [mfderiv_comp t (h₂.mdifferentiableAt (by simp)) (h₁.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,hz,map_zero]

variable {U : Opens P} {R : OriginalRealization U} {m b : ℕ}
  {X : Set (W U)} {N : NeatFrontier U X} {s : Side} {p q : W U} {L A : Path p q}
  (T : PreparedTipPair R m b N s L A)

theorem upper_in_side_band (t : I) : T.upper t ∈ sideSet U s ∩ H1.band R m b :=
  (show T.upperHom (1,t) = T.upper t from T.upperHom.apply_one t) ▸ T.upper_side (1,t)

def upperTrace (t : I) : sideBase U s :=
  sideRead (T.upper t) (upper_in_side_band T t).1

theorem upperTrace_continuous : Continuous (upperTrace T) :=
  (haPi_smooth.continuous.comp T.upper.continuous).subtype_mk _

theorem upperTrace_eq (t : I) : sideIn U s (upperTrace T t) = T.upper t :=
  sideIn_read _ _

def upperSidePath : Path (upperTrace T 0) (upperTrace T 1) :=
  ⟨⟨upperTrace T,upperTrace_continuous T⟩,rfl,rfl⟩

def sideBand (R : OriginalRealization U) (m b : ℕ) (s : Side) : Set (sideBase U s) :=
  sideIn U s ⁻¹' H1.band R m b

theorem sideBand_open : IsOpen (sideBand R m b s) :=
  (original_band_open R m b).preimage (sideIn_continuous U s)

theorem upperSidePath_band (t : I) : upperSidePath T t ∈ sideBand R m b s := by
  change sideIn U s (upperTrace T t) ∈ H1.band R m b
  rw [upperTrace_eq]
  exact (upper_in_side_band T t).2

/-- A finite compact graph of actual convex windows in the native four-side. -/
theorem actual_upper_middle_windows :
    Nonempty (MiddleWindows (upperSidePath T).toContinuousMap (sideBand R m b s) (Icc T.a T.d)) := by
  apply exists_middle_windows isCompact_Icc
  intro t _
  let x := upperSidePath T t
  have hi : (𝓘(ℝ,Euclidean4)).IsInteriorPoint x := by
    change x ∈ (𝓘(ℝ,Euclidean4)).interior (sideBase U s)
    rw [ModelWithCorners.interior_eq_univ]
    exact mem_univ _
  obtain ⟨e,he,_,_,_⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hi
  exact convex_window_from_chart e.toOpenPartialHomeomorph sideBand_open (upperSidePath_band T t) he

end Poincare4D.H1.Handle.I3UpperSide
