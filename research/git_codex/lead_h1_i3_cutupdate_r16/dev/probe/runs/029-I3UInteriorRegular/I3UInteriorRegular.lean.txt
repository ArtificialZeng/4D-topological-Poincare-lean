import I3UInteriorIsolation
import I3UInteriorCount
import I3UFrontierJetUse
import I3URebuildDisk
import I3CBoundaryImages

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3AttachingCircle I3DiskSource

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem exchange_safe_misses_frontier {X : Set (W U)}
    (N : NeatFrontier U X) (mode : Mode) {x : W U} (h : x ∈ exchangeSafe mode X) :
    x ∉ frontier X := by
  cases mode
  · exact fun hx => hx.2 h
  · exact fun hx => h ((neat_isClosed N).frontier_subset hx)

/-- Every surviving crossing on an old read keeps its differential rank. -/
theorem interior_survivor_regular {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (M : InteriorExchange B N) (r : M.Result)
    (hSafe : E.observed ∩ closure M.window ⊆ M.site.disk ∪ exchangeSafe M.mode X)
    (hFront : E.observed ∩ frontier r.tail = E.observed ∩ (frontier X \ M.site.disk))
    (j : Fin E.presentation.count) : DiskRegularAt r.neat (E.disk j).read := by
  intro z hz hLev
  let f := (E.disk j).read
  have hy : f z ∈ frontier r.tail := by rwa [neat_frontier_eq r.neat]
  have hObs : f z ∈ E.observed := mem_iUnion.mpr ⟨j,mem_image_of_mem f hz⟩
  have hOld : f z ∈ frontier X \ M.site.disk :=
    (hFront ▸ (show f z ∈ E.observed ∩ frontier r.tail from ⟨hObs,hy⟩)).2
  have hO : f z ∉ closure M.window := by
    intro hO
    exact (hSafe ⟨hObs,hO⟩).elim hOld.2
      (fun hs => exchange_safe_misses_frontier N M.mode hs hOld.1)
  exact scalar_regularity_within_off_exchange r.outside
    (((E.disk j).smooth z hz).mdifferentiableWithinAt (by simp))
    (DGP.disk_uniqueMDiff z hz) hOld.1 hO
    ((E.disk j).regular z hz (by simpa only [neat_frontier_eq N,mem_ofPred_eq] using hOld.1))

private theorem deriv_ne_zero_iff_fderiv {g : ℝ → ℝ} {t : ℝ} :
    deriv g t ≠ 0 ↔ fderiv ℝ g t ≠ 0 := by
  constructor
  · intro hn he
    exact hn (by rw [deriv,he,zero_apply])
  · intro hn he
    apply hn
    apply ContinuousLinearMap.ext
    intro v
    rw [zero_apply]
    calc
      fderiv ℝ g t v = fderiv ℝ g t (v • (1:ℝ)) := by simp
      _ = v • deriv g t := map_smul _ _ _
      _ = 0 := by rw [he,smul_zero]

private theorem iso_diskRadius_mem_sphere (z : ClosedDisk) (hz : ‖z.val‖ = 1) :
    Complex.orthonormalBasisOneI.repr z.val ∈ cutCircle := by
  rw [mem_sphere_zero_iff_norm,Complex.orthonormalBasisOneI.repr.norm_map]
  exact hz

/-- The boundary mark remains the exact same read when the support misses it. -/
def boundary_mark_off_exchange {X Y O : Set (W U)}
    {N : NeatFrontier U X} {L : NeatFrontier U Y} (h : Y \ O = X \ O)
    {s : Side} {f : Disk 2 → W U} (D : ExchangeBoundaryMark N s f)
    (hBoundary : Disjoint (f '' cutCircle) (closure O)) : ExchangeBoundaryMark L s f where
  lower_strict t := (strict_level_eq_off_exchange_closure N L h
    (fun ho => disjoint_left.mp hBoundary
      (mem_image_of_mem f (iso_diskRadius_mem_sphere _ (I3Collar.lower_diskRadius t))) ho)).mp
      (D.lower_strict t)
  upper := D.upper
  upper_smooth := D.upper_smooth
  upper_inj := D.upper_inj
  upper_rank := D.upper_rank
  upper_side := D.upper_side
  upper_exact := D.upper_exact
  upper_regular := by
    intro t ht hl
    obtain ⟨u,hu⟩ := longitude_surjective (⟨t,ht⟩ : unitInterval)
    have hEq : f (Complex.orthonormalBasisOneI.repr (upperSemicircle u).val) = D.upper t :=
      (D.upper_exact u).trans (congrArg (fun v : unitInterval => D.upper v.val) hu)
    have ho : D.upper t ∉ closure O := fun ho => disjoint_left.mp hBoundary
      ⟨_,iso_diskRadius_mem_sphere _ (I3Collar.upper_diskRadius u),hEq⟩ ho
    have hf : D.upper t ∈ frontier X := (frontier_eq_off_exchange_closure h _ ho).mpr
      (by rwa [neat_frontier_eq L])
    exact deriv_ne_zero_iff_fderiv.mpr (scalar_regularity_off_exchange h
      (D.upper_smooth.mdifferentiableAt (by simp)) hf ho
      (deriv_ne_zero_iff_fderiv.mp (D.upper_regular t ht
        (by simpa only [neat_frontier_eq N,mem_ofPred_eq] using hf))))

end Poincare4D.H1.Handle.I3U
