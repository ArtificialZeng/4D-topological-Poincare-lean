import WholeRegularArcTube
import ActualOriginalRegularEndArcs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.RegularEmbeddedArcTube
open ManifoldArcRealization ActualOriginalRegularEndArcs

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Genuine uniform transverse closed tube, with the SAME prescribed endpoints,
actual C∞ partial diffeomorphism, same whole axis and image inside D. This data
are produced; they are never an assumed tubular-neighborhood certificate. -/
structure RegularArcTube (D:Set M) (p q:M) where
  center : ℝ→M
  smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4) ∞ center
  initial : center 0=p
  terminal : center 1=q
  center_mem : ∀t∈Icc (0:ℝ) 1,center t∈D
  center_inj : InjOn center (Icc (0:ℝ) 1)
  center_regular : ∀t∈Icc (0:ℝ) 1,
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4) center t (1:ℝ)≠0
  chart : PartialDiffeomorph ArcModel 𝓘(ℝ,Euclidean4) ArcParameters M ∞
  radius : ℝ
  radius_pos : 0<radius
  axis : ∀t:ℝ,chart (t,0)=center t
  source : ∀z:ClosedArcTubeDomain radius,(z.1.val,z.2.val)∈chart.source
  embedding : IsClosedEmbedding (arcTubeMap 𝓘(ℝ,Euclidean4) chart radius)
  image_mem : ∀z:ClosedArcTubeDomain radius,
    arcTubeMap 𝓘(ℝ,Euclidean4) chart radius z∈D

/-- The tube is built for the SAME gamma supplied by the actual arc producer. -/
theorem exists_tube_for_same_regular_arc [SigmaCompactSpace M]
    {D:Set M}(hD:IsOpen D){p q:M}(γ:ℝ→M)
    (hγ:ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4) ∞ γ)
    (h0:γ 0=p)(h1:γ 1=q)(hγD:∀t∈Icc (0:ℝ) 1,γ t∈D)
    (hinj:InjOn γ (Icc (0:ℝ) 1))
    (hreg:∀t∈Icc (0:ℝ) 1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4) γ t (1:ℝ)≠0) :
    ∃T:RegularArcTube D p q,T.center=γ := by
  obtain ⟨C,r,hr,haxis,hsource,hemb,hmem⟩ :=
    exists_closed_tube_around_regular_arc 𝓘(ℝ,Euclidean4) γ hγ hreg hinj hD hγD
  exact ⟨⟨γ,hγ,h0,h1,hγD,hinj,hreg,C,r,hr,haxis,hsource,hemb,hmem⟩,rfl⟩

/-- Mandatory genuine producer: internally obtain the real original-model arc
and thicken that same arc once, without metric/frame/tube inputs. -/
theorem exists_regular_arc_tube [SigmaCompactSpace M]
    {D:Set M}(hD:IsOpen D){p q:M}(hpq:p≠q)(hjoin:JoinedIn D p q) :
    Nonempty (RegularArcTube D p q) := by
  obtain ⟨γ,hγ,h0,h1,hγD,hinj,hreg⟩ :=
    exists_original_model_regular_arc hD hpq hjoin
  obtain ⟨T,_⟩ := exists_tube_for_same_regular_arc hD γ hγ h0 h1 hγD hinj hreg
  exact ⟨T⟩

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualControlledOpenEndPaths
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P}

/-- SAME original R alone produces full closed normal tubes in both previous
OPEN physical end tails from each next-tail ambient component relation.
The source arcs, sigma compactness, frames, complete metrics, actual ambient
charts and uniform positive radii are all internally supplied. -/
theorem exists_original_controlled_regular_end_tubes (R:OriginalRealization U) :
    ∃j:ℕ→ℕ,j 0=0 ∧ StrictMono j ∧ (∀m:ℕ,∃n:ℕ,m<j n) ∧ ∀n:ℕ,
      (∀p q:P,p≠q → bottom (U:Set P) p∈retainedSet R (j (n+1)) →
        bottom (U:Set P) q∈connectedComponentIn (retainedSet R (j (n+1)))
          (bottom (U:Set P) p) →
        Nonempty (RegularArcTube
          {z:P|bottom (U:Set P) z∈interior (retainedSet R (j n))} p q)) ∧
      (∀p q:U,p≠q → top (U:Set P) p∈retainedSet R (j (n+1)) →
        top (U:Set P) q∈connectedComponentIn (retainedSet R (j (n+1)))
          (top (U:Set P) p) →
        Nonempty (RegularArcTube
          {z:U|top (U:Set P) z∈interior (retainedSet R (j n))} p q)) := by
  letI : SigmaCompactSpace P := original_bottom_sigmaCompact R
  letI : SigmaCompactSpace U := original_top_sigmaCompact R
  obtain ⟨j,h0,hmono,hcofinal,harcs⟩ := exists_original_controlled_regular_end_arcs R
  refine ⟨j,h0,hmono,hcofinal,?_⟩
  intro n
  constructor
  · intro p q hpq hp hq
    obtain ⟨γ,hγ,hγ0,hγ1,hγD,hinj,hreg⟩ := (harcs n).1 p q hpq hp hq
    have hD : IsOpen {z:P|bottom (U:Set P) z∈interior (retainedSet R (j n))} :=
      isOpen_interior.preimage (bottom (U:Set P)).continuous
    obtain ⟨T,_⟩ := exists_tube_for_same_regular_arc hD γ hγ hγ0 hγ1 hγD hinj hreg
    exact ⟨T⟩
  · intro p q hpq hp hq
    obtain ⟨γ,hγ,hγ0,hγ1,hγD,hinj,hreg⟩ := (harcs n).2 p q hpq hp hq
    have hD : IsOpen {z:U|top (U:Set P) z∈interior (retainedSet R (j n))} :=
      isOpen_interior.preimage (top (U:Set P)).continuous
    obtain ⟨T,_⟩ := exists_tube_for_same_regular_arc hD γ hγ hγ0 hγ1 hγD hinj hreg
    exact ⟨T⟩

end Poincare4D.RegularEmbeddedArcTube
