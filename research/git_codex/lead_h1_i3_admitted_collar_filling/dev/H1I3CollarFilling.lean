import H1I3CollarGlue
import H1I3CollarTraces

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.H1.Handle.I3Collar
open I3DiskSource
open Section10Skeleton OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology

theorem shellInAnnulus_embedding {r v : ℝ} (hrv : r ≤ v) :
    IsEmbedding (fun z : outerRegion v => diskInAnnulus z.val (hrv.trans z.property)) := by
  apply ((IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : CollarAnnulus r → ℂ)).of_comp_iff).mp
  exact (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : ClosedDisk → ℂ)).comp
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : outerRegion v → ClosedDisk))

theorem collar_feet_ne {T : Type*} [TopologicalSpace T] {r : ℝ}
    (A : C(CollarAnnulus r,T)) (hA : IsEmbedding A) (hr : r ≤ 1) {p' q' : T}
    (hp : A (lowerOnAnnulus hr 0) = p') (hq : A (lowerOnAnnulus hr 1) = q') :
    p' ≠ q' := by
  intro he
  have h := hA.injective (hp.trans (he.trans hq.symm))
  have hre := congrArg (fun z : CollarAnnulus r => z.val.re) h
  change (lowerSemicircle 0 : ℂ).re = (lowerSemicircle 1 : ℂ).re at hre
  rw [lowerSemicircle_coe,lowerSemicircle_coe] at hre
  norm_num at hre

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Fill the admitted boundary using the actual original homotopy in the same strict band. -/
theorem fill_original_side_disk_with_admitted_collar
    (R : OriginalRealization U) (m b : ℕ) (X : Set (W U)) (s : Side)
    {p q p' q' : W U} (γ δ : Path p q) (Δ : γ.Homotopy δ)
    (lPath : Path p' p) (rPath : Path q q') {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (A : C(CollarAnnulus r,W U)) (hEmbed : IsEmbedding A)
    (hp : A (lowerOnAnnulus hr1.le 0) = p') (hq : A (lowerOnAnnulus hr1.le 1) = q')
    (ηL : ((lPath.trans γ).trans rPath).Homotopy (lowerBoundaryPath A hr1.le hp hq))
    (ηU : ((lPath.trans δ).trans rPath).Homotopy (upperBoundaryPath A hr1.le hp hq))
    (hLeft : ∀ t, lPath t ∈ (X ∩ sideSet U s) ∩ H1.band R m b)
    (hRight : ∀ t, rPath t ∈ (X ∩ sideSet U s) ∩ H1.band R m b)
    (hΔ : ∀ z, Δ z ∈ H1.band R m b)
    (hL : ∀ z, ηL z ∈ X ∩ H1.band R m b)
    (hU : ∀ z, ηU z ∈ sideSet U s ∩ H1.band R m b)
    (hA : ∀ z, A z ∈ H1.band R m b) :
    ∃ (v : ℝ) (hrv : r < v) (_hv : v < 1) (u : ℝ) (hu : 0 < u) (huv : u < v)
      (F : C(ClosedDisk,W U)),
      (∀ z, F z ∈ H1.band R m b) ∧
      (∀ z (hz : z ∈ innerRegion u),
        F z = diskDescend (spliceBoundaryHomotopy lPath rPath Δ ηL ηU) (innerPoint hu z hz)) ∧
      (∀ z (hz : z ∈ middleRegion u v),
        F z = A (middlePoint hu huv hrv.le _hv.le z hz)) ∧
      (∀ z (hz : v ≤ diskRadius z), F z = A (diskInAnnulus z (hrv.le.trans hz))) ∧
      IsEmbedding (fun z : outerRegion v => F z.val) ∧
      (∀ t, F (lowerSemicircle t) = lowerBoundaryPath A hr1.le hp hq t) ∧
      (∀ t, F (upperSemicircle t) = upperBoundaryPath A hr1.le hp hq t) ∧
      (∀ t, upperBoundaryPath A hr1.le hp hq t ∈ sideSet U s) ∧ p' ≠ q' := by
  let v := (r+1)/2
  have hrv : r < v := by dsimp [v]; linarith
  have hv : v < 1 := by dsimp [v]; linarith
  have hv0 : 0 < v := hr0.trans hrv
  let u := v/2
  have hu : 0 < u := half_pos hv0
  have huv : u < v := half_lt_self hv0
  let H := spliceBoundaryHomotopy lPath rPath Δ ηL ηU
  have hH : ∀ z, H z ∈ H1.band R m b :=
    spliceBoundaryHomotopy_mem lPath rPath Δ ηL ηU (fun t => (hLeft t).2) (fun t => (hRight t).2)
      hΔ (fun z => (hL z).2) (fun z => (hU z).2)
  let D := diskDescend H
  have hD (z : ClosedDisk) : D z ∈ H1.band R m b := by
    obtain ⟨w,rfl⟩ := diskQuotient_surjective z
    exact (diskDescend_apply H w).symm ▸ hH w
  have hC := diskDescend_boundary_contact A hr1.le hp hq H
  let F := annularGlue D A hu huv hrv.le hv.le hC
  have ho (z : ClosedDisk) (hz : v ≤ diskRadius z) :
      F z = A (diskInAnnulus z (hrv.le.trans hz)) :=
    annularGlue_outer D A hu huv hrv.le hv.le hC z hz
  have he : (fun z : outerRegion v => F z.val) =
      A ∘ (fun z : outerRegion v => diskInAnnulus z.val (hrv.le.trans z.property)) :=
    funext (fun z => ho z.val z.property)
  refine ⟨v,hrv,hv,u,hu,huv,F,annularGlue_mem D A hu huv hrv.le hv.le hC _ hD hA,
    annularGlue_inner D A hu huv hrv.le hv.le hC,
    annularGlue_middle D A hu huv hrv.le hv.le hC,ho,?_,?_,?_,?_,collar_feet_ne A hEmbed hr1.le hp hq⟩
  · rw [he]
    exact hEmbed.comp (shellInAnnulus_embedding hrv.le)
  · intro t
    exact ho _ (hv.le.trans (lower_diskRadius t).ge)
  · intro t
    exact ho _ (hv.le.trans (upper_diskRadius t).ge)
  · intro t
    have h : ηU (1,t) = upperBoundaryPath A hr1.le hp hq t := ηU.apply_one t
    exact h ▸ (hU (1,t)).1

end Poincare4D.H1.Handle.I3Collar
