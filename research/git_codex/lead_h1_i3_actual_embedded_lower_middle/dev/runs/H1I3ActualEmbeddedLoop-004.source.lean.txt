import H1I3NativePostSmoothing
import H1I3PostSmoothingAuxiliarySlice
import DifferentialGeometry.Topology.Manifold.OpenSubtype

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3NativePeriodic
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The change from the boundaryless interior atlas to the original open
subtype atlas has a smooth inverse on the same points. -/
theorem physicalInterior_val_derivative_injective (x : PhysicalInterior U) :
    let _ := physicalAtlas U
    Injective (mfderiv physicalModel nativeModel (Subtype.val : PhysicalInterior U → W U) x) := by
  let _ := physicalAtlas U
  let _ : IsManifold physicalModel ∞ (PhysicalInterior U) := physicalInterior_manifold U
  let toOld : PhysicalInterior U → PhysicalInterior U := id
  have hto : ContMDiff physicalModel nativeModel ∞ toOld := by
    simpa only [physicalModel,ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left,toOld]
      using contMDiff_interiorAtlas_id nativeModel ∞ (M := PhysicalInterior U)
  have hfrom : ContMDiff nativeModel physicalModel ∞ toOld := by
    simpa only [physicalModel,ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right,toOld]
      using contMDiff_id_interiorAtlas nativeModel ∞ (M := PhysicalInterior U)
  have hd := mfderiv_comp x (hfrom.mdifferentiableAt (by simp) (x := toOld x))
    (hto.mdifferentiableAt (by simp) (x := x))
  change mfderiv physicalModel physicalModel id x =
    (mfderiv nativeModel physicalModel toOld x).comp (mfderiv physicalModel nativeModel toOld x) at hd
  rw [mfderiv_id] at hd
  have hleft : LeftInverse (mfderiv nativeModel physicalModel toOld x)
      (mfderiv physicalModel nativeModel toOld x) := fun v =>
    (congrArg (fun B => B v) hd).symm
  have hval : MDifferentiableAt nativeModel nativeModel (Subtype.val : PhysicalInterior U → W U)
      (toOld x) :=
    (contMDiff_subtype_val (U := PhysicalInterior U) (I := nativeModel) (n := ∞)).mdifferentiableAt
      (by simp)
  have hcomp := mfderiv_comp x hval (hto.mdifferentiableAt (by simp))
  change mfderiv physicalModel nativeModel (Subtype.val : PhysicalInterior U → W U) x =
    (mfderiv nativeModel nativeModel (Subtype.val : PhysicalInterior U → W U) x).comp
      (mfderiv physicalModel nativeModel toOld x) at hcomp
  have happ (v : TangentSpace physicalModel x) :
      mfderiv physicalModel nativeModel (Subtype.val : PhysicalInterior U → W U) x v =
        mfderiv physicalModel nativeModel toOld x v :=
    (congrArg (fun D => D v) hcomp).trans
      (DifferentialGeometry.mfderiv_subtype_val_apply (I := nativeModel) (PhysicalInterior U) x
        (mfderiv physicalModel nativeModel toOld x v))
  change Injective (mfderiv physicalModel nativeModel (Subtype.val : PhysicalInterior U → W U) x)
  intro v w he
  exact hleft.injective ((happ v).symm.trans (he.trans (happ w)))

theorem physicalInterior_val_curve_regular (g : ℝ → PhysicalInterior U) :
    let _ := physicalAtlas U
    ContMDiff 𝓘(ℝ) physicalModel ∞ g →
    ∀ u, mfderiv 𝓘(ℝ) physicalModel g u 1 ≠ 0 →
      mfderiv 𝓘(ℝ) nativeModel (Subtype.val ∘ g) u 1 ≠ 0 := by
  let _ := physicalAtlas U
  change ContMDiff 𝓘(ℝ) physicalModel ∞ g →
    ∀ u, mfderiv 𝓘(ℝ) physicalModel g u 1 ≠ 0 →
      mfderiv 𝓘(ℝ) nativeModel (Subtype.val ∘ g) u 1 ≠ 0
  intro hg u hreg hz
  rw [mfderiv_comp u ((physicalInterior_val_smooth U).mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply, ← map_zero
      (mfderiv physicalModel nativeModel (Subtype.val : PhysicalInterior U → W U) (g u))] at hz
  exact hreg (physicalInterior_val_derivative_injective (g u) hz)

end Poincare4D.H1.Handle.I3NativePeriodic

namespace Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  (T : PreparedTipPair R m b N s L A)

theorem sampleTime_continuous : Continuous T.sampleTime := by
  unfold sampleTime
  fun_prop

theorem sampleTime_single_turn {t : I} (ht : t ∈ Icc T.a T.d) :
    T.sampleTime t ∈ Ioo 0 (1/2) := by
  have ha : (T.a : ℝ) ≤ (t : ℝ) := ht.1
  have hd : (t : ℝ) ≤ (T.d : ℝ) := ht.2
  rw [T.a_exact] at ha
  rw [T.d_exact] at hd
  have h₀ : T.firstTime < (t : ℝ) := by unfold firstTime; linarith [T.ε_pos]
  have h₁ : (t : ℝ) < T.lastTime := by unfold lastTime; linarith [T.ε_pos]
  exact ⟨by simpa only [T.sampleTime_first] using T.sampleTime_mono h₀,
    by simpa only [T.sampleTime_last] using T.sampleTime_mono h₁⟩

theorem sampleTime_affine (u : ℝ) :
    T.sampleTime u = (-T.firstTime) / (2 * (T.lastTime - T.firstTime)) +
      (1 / (2 * (T.lastTime - T.firstTime))) * u := by
  unfold sampleTime
  ring

/-- The actual smooth slice in the original native physical interior. -/
theorem native_embedded_middle_loop :
    let _ := physicalAtlas U
    ∃ g : ℝ → PhysicalInterior U, ContMDiff 𝓘(ℝ) physicalModel ∞ g ∧ Periodic g 1 ∧
      EqOn g T.nativeCurve T.protectedClosed ∧
      (∀ u, mfderiv 𝓘(ℝ) physicalModel g u 1 ≠ 0) ∧
      (∀ u v, g u = g v → ∃ k : ℤ, v = u+k) ∧
      ∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ T.middle.control.domain := by
  let _ := physicalAtlas U
  let _ : IsManifold physicalModel ∞ (PhysicalInterior U) := physicalInterior_manifold U
  obtain ⟨c,hc,hper,hfixed,hreg,hinj,hread,_⟩ := T.native_post_smoothing_slice_data
  obtain ⟨g,hg,hp,he,hr,hi,hgraph⟩ :=
    embedded_five_dimensional_loop_read_in_open_middle_window (I5 := physicalModel)
      isClosed_Icc T.middle Subtype.val continuous_subtype_val
      (fun t => T.sampleTime t) (T.sampleTime_continuous.comp continuous_subtype_val)
      hc hper T.sliceOpen_isOpen T.sliceOpen_periodic
      T.protectedClosed_isClosed T.protectedClosed_periodic T.protectedClosed_subset_sliceOpen
      hreg hinj hread
  exact ⟨g,hg,hp,fun t ht => (he t ht).trans
    (hfixed (T.sliceOpen_subset_envelope (T.protectedClosed_subset_sliceOpen ht))),hr,hi,hgraph⟩

theorem middle_read_smooth_regular (g : ℝ → PhysicalInterior U) :
    let _ := physicalAtlas U
    ContMDiff 𝓘(ℝ) physicalModel ∞ g →
    (∀ u, mfderiv 𝓘(ℝ) physicalModel g u 1 ≠ 0) →
    ContMDiff 𝓘(ℝ) nativeModel ∞ (fun t : ℝ => (g (T.sampleTime t)).val) ∧
    ∀ t : ℝ, mfderiv 𝓘(ℝ) nativeModel (fun v : ℝ => (g (T.sampleTime v)).val) t 1 ≠ 0 := by
  let _ := physicalAtlas U
  change ContMDiff 𝓘(ℝ) physicalModel ∞ g → (∀ u, mfderiv 𝓘(ℝ) physicalModel g u 1 ≠ 0) → _
  intro hg hreg
  have hsm := (physicalInterior_val_smooth U).comp hg
  have ha : ContDiff ℝ ∞ T.sampleTime := by unfold sampleTime; fun_prop
  refine ⟨hsm.comp ha.contMDiff,?_⟩
  let c := (-T.firstTime) / (2 * (T.lastTime - T.firstTime))
  let slope := 1 / (2 * (T.lastTime - T.firstTime))
  have hpos : 0 < slope := one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr T.first_lt_last))
  intro t
  have ht : T.sampleTime t = c+slope*t := T.sampleTime_affine t
  exact (regular_affine_germ hpos.ne' (ht ▸ hsm.contMDiffAt (x := T.sampleTime t))
    (ht ▸ physicalInterior_val_curve_regular g hg _ (hreg (T.sampleTime t)))
    (Filter.Eventually.of_forall (fun u => congrArg (Subtype.val ∘ g) (T.sampleTime_affine u)))).2

theorem middle_read_injOn (g : ℝ → PhysicalInterior U)
    (hinj : ∀ u v, g u = g v → ∃ k : ℤ, v = u+k) :
    InjOn (fun t : I => (g (T.sampleTime t)).val) (Icc T.a T.d) := by
  intro t ht u hu e
  obtain ⟨k,hk⟩ := hinj _ _ (Subtype.ext e)
  have ht' := T.sampleTime_single_turn ht
  have hu' := T.sampleTime_single_turn hu
  have hklo : (-1 : ℝ) < (k : ℝ) := by linarith [ht'.2,hu'.1]
  have hkhi : (k : ℝ) < 1 := by linarith [hu'.2,ht'.1]
  have hzero : k = 0 := by
    have hl : (-1 : ℤ) < k := by exact_mod_cast hklo
    have hh : k < 1 := by exact_mod_cast hkhi
    omega
  rw [hzero,Int.cast_zero,add_zero] at hk
  exact Subtype.ext (T.sampleTime_mono.injective hk.symm)

end Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
