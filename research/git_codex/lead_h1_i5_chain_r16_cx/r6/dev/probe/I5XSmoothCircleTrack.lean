import I5XPeriodicGerm
import I5XLevelNearHomotopy

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport IndexOnePartner

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def nativeFrontierPeriodicRead {X : Set (W U)} (N : NeatFrontier U X)
    (g : ℝ → I5CollarInterior U) (hp : Periodic g 1)
    (hs : ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ g) (hl : ∀ t, N.ρ (g t).val = N.c) :
    C(CollarCircle,frontier X) :=
  frontierPeriodicRead N (Subtype.val ∘ g) (hp.comp Subtype.val)
    (i5CollarInterior_val_smooth.comp hs) hl

@[simp] theorem nativeFrontierPeriodicRead_coe {X : Set (W U)} (N : NeatFrontier U X)
    {g : ℝ → I5CollarInterior U} (hp : Periodic g 1)
    (hs : ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ g) (hl : ∀ t, N.ρ (g t).val = N.c)
    (t : ℝ) : (nativeFrontierPeriodicRead N g hp hs hl (t : CollarCircle)).val = (g t).val :=
  frontierPeriodicRead_coe N (hp.comp Subtype.val) (i5CollarInterior_val_smooth.comp hs) hl t

theorem periodicFrontierRead_interior_band {X B : Set (W U)} (N : NeatFrontier U X)
    {g : ℝ → I5CollarInterior U} (hp : Periodic g 1)
    (hs : ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ g) (hl : ∀ t, N.ρ (g t).val = N.c)
    (hb : ∀ t, (g t).val ∈ B) (q : CollarCircle) :
    (nativeFrontierPeriodicRead N g hp hs hl q).val ∈ B ∩ interiorStratum U := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
  change (nativeFrontierPeriodicRead N g hp hs hl (t : CollarCircle)).val ∈ _
  rw [nativeFrontierPeriodicRead_coe]
  refine ⟨hb t,?_⟩
  rw [I3Middle.physical_interior_native]
  exact (g t).property

/-- Replace a continuous circle by a smooth periodic level read, and keep
the actual free homotopy in the original open band. -/
theorem smooth_circle_with_band_track {X B : Set (W U)} (N : NeatFrontier U X) (hB : IsOpen B)
    (f : C(CollarCircle,frontier X)) (hf : ∀ q, (f q).val ∈ B ∩ interiorStratum U) :
    ∃ (g : ℝ → I5CollarInterior U) (hp : Periodic g 1)
      (hs : ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ g) (hl : ∀ t, N.ρ (g t).val = N.c),
      (∀ t, (g t).val ∈ B) ∧
      ∃ H : f.Homotopy (nativeFrontierPeriodicRead N g hp hs hl), ∀ z, (H z).val ∈ B := by
  obtain ⟨A,hA,hAd,hTrack⟩ := frontier_circle_homotopy_control N hB f hf
  let l (q : CollarCircle) : I5CollarInterior U := ⟨(f q).val,by
    change (f q).val ∈ nativeModel.interior (W U)
    rw [← I3Middle.physical_interior_native]
    exact (hf q).2⟩
  have hl : Continuous l := (continuous_subtype_val.comp f.continuous).subtype_mk _
  let γ (t : ℝ) := l (t : CollarCircle)
  have hg := hl.comp (AddCircle.continuous_mk' (1:ℝ))
  have hLev (t : ℝ) : N.ρ (γ t).val = N.c := N.frontier_subset (f (t : CollarCircle)).property
  obtain ⟨g,hs,hp,hclose⟩ := smooth_periodic_neat_level_in_band N hB hg
    (periodic_of_circle l) hLev (fun t => (hf (t : CollarCircle)).1) hA hAd
  obtain ⟨a,has,ha⟩ := smooth_intrinsic_circle_read hs (fun t => (hclose t).1.2)
  have hap : Periodic a 1 := fun t => Subtype.ext ((ha _).trans ((hp t).trans (ha t).symm))
  have hal (t : ℝ) : N.ρ (a t).val = N.c := (congrArg N.ρ (ha t)).trans (hclose t).2.1
  have hab (t : ℝ) : (a t).val ∈ B := (ha t).symm ▸ (hclose t).1.1
  refine ⟨a,hap,has,hal,hab,hTrack _ ?_⟩
  intro q
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
  change ((f (t : CollarCircle)).val,(nativeFrontierPeriodicRead N a hap has hal (t : CollarCircle)).val) ∈ A
  rw [nativeFrontierPeriodicRead_coe,ha]
  exact (hclose t).2.2

/-- The single-slice embedding supplier with the requested pointwise
open control retained, before imposing finite-family avoidance. -/
theorem embed_near_periodic_level {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin 5 → ℝ) H} [IsManifold I ∞ M] [I.Boundaryless]
    {f : M → ℝ} {c : ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hreg : ∀ x, f x = c → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x)
    {γ : ℝ → M} (hg : ContMDiff 𝓘(ℝ) I ∞ γ) (hp : Periodic γ 1) (hl : ∀ t, f (γ t) = c)
    {O : Set (M × M)} (hO : IsOpen O) (hDiag : ∀ x, (x,x) ∈ O) :
    ∃ g : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ g ∧ Periodic g 1 ∧
      (∀ t, f (g t) = c ∧ (γ t,g t) ∈ O) ∧ isEmbeddedSlice I (fun t _ => g t) 0 := by
  let h (t _s : ℝ) := γ t
  have hsm : ContMDiff 𝓘(ℝ,ℝ × ℝ) I ∞ (uncurry h) := hg.comp contDiff_fst.contMDiff
  obtain ⟨a,ha,hap,hal,_,hnear,hemb⟩ :=
    exists_embedded_slices (I := I) (h := h)
      (U := ∅) (P := ∅) (O := O) (by decide : 5 ≤ 5) hf hreg hsm
      (fun t _ => hp t) (fun t _ => hl t)
      isOpen_empty (fun _ _ => Iff.rfl) isClosed_empty (fun _ _ => Iff.rfl) subset_rfl
      (fun _ hz => hz.elim) (fun _ _ _ hz => hz.elim) hO hDiag
  exact ⟨fun t => a t 0,ha.comp (contDiff_id.prodMk contDiff_const).contMDiff,
    fun t => hap t 0,fun t => ⟨hal t 0,hnear t 0⟩,hemb 0 (by simp)⟩

end Poincare4D.H1.Handle.I5X
