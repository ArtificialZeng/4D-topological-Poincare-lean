import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_NeckGuideClearance5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideSheetSigns5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Oriented guide tubes with one common chart multiplier at both actual
endpoints. This is the signed version of the closed-obstacle guide producer. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section NeckGuides
variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ : ControlRadius} {ι χ τ : Type}
  (orient : SmoothOrientation4D M) (S : AnnularSphereCollarDualSystem r δ ι τ)
  (pair : χ → ι)
  (L : χ → AnnularCInfFramedSphere M ∅)
  (G : χ×Bool → AnnularCInfFramedSphere M ∅)
  (lp gp : χ×Bool → SphereS2)
  (x : χ×Bool → Bool → SphereS2)

theorem exists_step3NeckGuideTubes_oriented
    (hfin : ∀ i, {k : χ | pair k=i}.Finite)
    (hinj : Function.Injective (fun a : (χ×Bool)×Bool => (pair a.1.1,x a.1 a.2)))
    (hx : ∀ q b, x q b∈step3GuideRegion S (pair q.1))
    (hne : ∀ i, (step3GuideRegion S i).Nonempty) (hproper : ∀ i, (step3GuideRegion S i)ᶜ.Nonempty)
    (hLhit : ∀ q : χ×Bool, (L q.1).core (lp q)=(S.sph (pair q.1)).core (x q q.2))
    (hGhit : ∀ q : χ×Bool, (G q).core (gp q)=(S.sph (pair q.1)).core (x q (!q.2)))
    (hLonly : ∀ (k : χ) (w : SphereS2) (i : ι), (L k).core w∈Set.range (S.sph i).core →
      i=pair k ∧ ∃ b : Bool, w=lp (k,b))
    (hGonly : ∀ (q : χ×Bool) (w : SphereS2) (i : ι), (G q).core w∈Set.range (S.sph i).core →
      i=pair q.1 ∧ w=gp q)
    (hLlf : LocallyFinite (fun k => Set.range (L k).core))
    (hGlf : LocallyFinite (fun q => Set.range (G q).core))
    (Disc : Set M) (hDiscClosed : IsClosed Disc) (hDisc : ∀ i, Disjoint Disc (Set.range (S.sph i).core))
    (UL UG : χ×Bool → Set SphereS2) (hUL : ∀ q, IsOpen (UL q)) (hUG : ∀ q, IsOpen (UG q))
    (hULhit : ∀ q, lp q∈UL q) (hUGhit : ∀ q, gp q∈UG q) :
    ∃ (V : χ×Bool → Set M) (ρ : χ×Bool → ℝ) (E : χ×Bool → Euc4 → M) (inv : χ×Bool → M → Euc4) (ε : χ×Bool→ℤ),
      (∀ q, IsCompact (closure (V q))) ∧ Pairwise (Disjoint on fun q => closure (V q)) ∧
      LocallyFinite (fun q => closure (V q)) ∧
      (∀ q, Disjoint (closure (V q)) (step3NeckGuideObstacle S pair L G Disc UL UG q)) ∧
      ∀ q, 0<ρ q ∧ ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (E q) ∧
        Set.InjOn (E q) (Metric.thickening (ρ q) step3GuideAxis) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (E q z) ∘ E q) z)) ∧
        E q '' Metric.thickening (ρ q) step3GuideAxis ⊆ V q ∧
        IsOpen (E q '' Metric.thickening (ρ q) step3GuideAxis) ∧
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (inv q) (E q '' Metric.thickening (ρ q) step3GuideAxis) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis, inv q (E q z)=z) ∧
        (∀ y ∈ E q '' Metric.thickening (ρ q) step3GuideAxis, E q (inv q y)=y) ∧
        (∀ y ∈ E q '' Metric.thickening (ρ q) step3GuideAxis, inv q y ∈ Metric.thickening (ρ q) step3GuideAxis) ∧
        E q (step3GuideAxisParam (if q.2 then 1 else -1)) = (L q.1).core (lp q) ∧
        E q (step3GuideAxisParam (if q.2 then -1 else 1)) = (G q).core (gp q) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis,
          E q z ∈ Set.range (S.sph (pair q.1)).core ↔ z 0=0 ∧ z 1=0) ∧
        (ε q=1 ∨ ε q= -1) ∧
        (∀ (d : Bool) (α : Euc 2→M) (y : Euc 2), α y=(S.sph (pair q.1)).core (x q d) →
          manifoldTransverseSign4D orient α
            (fun v:Euc 2=>E q (step3GuideAxisParam (if d then 1 else -1)+euc4IncR_A6 v)) y 0 =
          ε q * manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D (S.sph (pair q.1)) (x q d)) y (sphereLocalCoord4D (x q d))) := by
  let pair' : χ×Bool → ι := fun q => pair q.1
  let Z : ι → Set SphereS2 := fun _ => ∅
  have hfin' : ∀ i, {q : χ×Bool | pair' q=i}.Finite := step3_neck_incidence_finite pair hfin
  obtain ⟨X⟩ := exists_step3_sphereArcStrips_guideRegion_4d S pair' x Z hfin' hinj
    (fun q b => ⟨hx q b,Set.notMem_empty _⟩) hne hproper (fun _ => Set.finite_empty)
  let O := fun q => (step3NeckGuideObstacle S pair L G Disc UL UG q)ᶜ
  have hO : ∀ q, IsOpen (O q) := fun q =>
    (step3NeckGuideObstacle_closed S pair L G Disc hDiscClosed hLlf hGlf UL UG hUL hUG q).isOpen_compl
  have hArc := step3NeckGuideArc_avoids_obstacle S pair L G lp gp x X hLhit hGhit hLonly hGonly Disc hDisc UL UG hULhit hUGhit
  obtain ⟨V,ρ,E,inv,hVc,hVpw,hVlf,hVsub,hE⟩ := exists_step3GuideTubeFamily_4d S X hfin' O hO hArc
  have hex (q : χ×Bool) : ∃ ε : ℤ,(ε=1 ∨ ε= -1) ∧
      ∀ (d : Bool) (α : Euc 2→M) (y : Euc 2), α y=(S.sph (pair q.1)).core (x q d) →
        manifoldTransverseSign4D orient α
          (fun v:Euc 2=>E q (step3GuideAxisParam (if d then 1 else -1)+euc4IncR_A6 v)) y 0 =
        ε * manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D (S.sph (pair q.1)) (x q d)) y (sphereLocalCoord4D (x q d)) := by
    obtain ⟨hr,hsm,hinj',hbij,hsub,ho,hinv,hl,hh,hm,haxis,hs⟩ := hE q
    exact step3GuideArc_endpoint_signs orient S X q hr (E q) (inv q) hsm ho hinv hl hh hm hs haxis
  choose ε hε hsign using hex
  refine ⟨V,ρ,E,inv,ε,hVc,hVpw,hVlf,fun q => Set.disjoint_left.mpr (fun y hy => hVsub q hy),?_⟩
  intro q
  obtain ⟨hr,hsm,hinj',hbij,hsub,ho,hinv,hl,hh,hm,haxis,hs⟩ := hE q
  refine ⟨hr,hsm,hinj',hbij,hsub,ho,hinv,hl,hh,hm,?_,?_,hs,hε q,hsign q⟩
  · rw [haxis,step3GuideArcPt,X.arcPt_endpoint]
    exact (hLhit q).symm
  · have hsign : (if q.2 then (-1:ℝ) else 1) = if !q.2 then 1 else -1 := by cases q.2 <;> rfl
    rw [hsign,haxis,step3GuideArcPt,X.arcPt_endpoint]
    exact (hGhit q).symm

end NeckGuides
#print axioms exists_step3NeckGuideTubes_oriented
end Poincare4DModern.Outer
