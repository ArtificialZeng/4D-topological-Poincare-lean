import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideTube5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CollarNeighborhoods5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Locally finite disjoint tubes on the actual original sphere system.
The guides and tubes respect arbitrary additional open clearance and the
entire closed small Whitney collars. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold
section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ : ControlRadius} {ι χ κ : Type}
  (S : AnnularSphereCollarDualSystem r δ ι κ)
  {pair : χ → ι} {x : χ → Bool → SphereS2} {Z : ι → Set SphereS2}
  (X : Step3SphereArcStrips5D pair x (fun i => (step3GuideRegion S i)ᶜ ∪ Z i))

def step3GuideArcPt (k : χ) (s : ℝ) : M := (S.sph (pair k)).core (X.arcPt k s)

def step3GuideArcImage (k : χ) : Set M := step3GuideArcPt S X k '' Set.Icc (-1:ℝ) 1

lemma step3GuideArcImage_compact (k : χ) : IsCompact (step3GuideArcImage S X k) :=
  isCompact_Icc.image ((S.sph (pair k)).core.continuous.comp (X.arcPt_continuous k))

lemma step3GuideArcImage_nonempty (k : χ) : (step3GuideArcImage S X k).Nonempty :=
  ⟨step3GuideArcPt S X k 0,⟨0,by norm_num,rfl⟩⟩

lemma step3GuideArcImage_sub_core (k : χ) : step3GuideArcImage S X k ⊆ Set.range (S.sph (pair k)).core := by
  rintro _ ⟨s,hs,rfl⟩; exact ⟨X.arcPt k s,rfl⟩

lemma step3GuideArcPt_avoid (k : χ) (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
    step3GuideArcPt S X k s ∉ ((⋃ j ∈ ({j : ι | j ≠ pair k} : Set ι),Set.range (S.sph j).core) ∪ S.ObsCol) := by
  have hbad := Set.disjoint_left.mp (X.arcImage_avoid k) ⟨s,hs,rfl⟩
  change X.arcPt k s ∈ step3GuideRegion S (pair k)
  by_contra hn
  exact hbad (Or.inl hn)

lemma step3GuideArcImage_pairwise : Pairwise (Disjoint on step3GuideArcImage S X) := by
  intro k l hkl
  change Disjoint (step3GuideArcImage S X k) (step3GuideArcImage S X l)
  rw [Set.disjoint_left]
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  by_cases hp : pair k=pair l
  · have h : (S.sph (pair k)).core (X.arcPt k s) = (S.sph (pair k)).core (X.arcPt l t) := by
      change (S.sph (pair l)).core (X.arcPt l t) = (S.sph (pair k)).core (X.arcPt k s) at he
      rw [← hp] at he; exact he.symm
    have hst := S.sph_inj (pair k) h
    exact Set.disjoint_left.mp (X.arcImage_disjoint hkl hp) ⟨s,hs,rfl⟩ ⟨t,ht,hst.symm⟩
  · exact step3GuideArcPt_avoid S X k s hs (Or.inl (mem_iUnion₂.mpr
      ⟨pair l,(fun h => hp h.symm),⟨X.arcPt l t,he⟩⟩))

lemma step3GuideArcImage_locallyFinite (hfin : ∀ i, {k : χ | pair k=i}.Finite) :
    LocallyFinite (step3GuideArcImage S X) :=
  (step3_locallyFinite_of_finite_incidence S.sph_lf pair hfin).subset (step3GuideArcImage_sub_core S X)

theorem exists_step3GuideTubeFamily_4d
    (hfin : ∀ i, {k : χ | pair k=i}.Finite)
    (O : χ → Set M) (hO : ∀ k, IsOpen (O k)) (hKO : ∀ k, step3GuideArcImage S X k ⊆ O k) :
    ∃ (V : χ → Set M) (ρ : χ → ℝ) (E : χ → Euc4 → M) (inv : χ → M → Euc4),
      (∀ k, IsCompact (closure (V k))) ∧ Pairwise (Disjoint on fun k => closure (V k)) ∧
      LocallyFinite (fun k => closure (V k)) ∧
      (∀ k, closure (V k) ⊆ O k) ∧
      (∀ k, 0<ρ k ∧ ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (E k) ∧
        Set.InjOn (E k) (Metric.thickening (ρ k) step3GuideAxis) ∧
        (∀ z ∈ Metric.thickening (ρ k) step3GuideAxis,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (E k z) ∘ E k) z)) ∧
        E k '' Metric.thickening (ρ k) step3GuideAxis ⊆ V k ∧
        IsOpen (E k '' Metric.thickening (ρ k) step3GuideAxis) ∧
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (inv k) (E k '' Metric.thickening (ρ k) step3GuideAxis) ∧
        (∀ z ∈ Metric.thickening (ρ k) step3GuideAxis, inv k (E k z)=z) ∧
        (∀ y ∈ E k '' Metric.thickening (ρ k) step3GuideAxis, E k (inv k y)=y) ∧
        (∀ y ∈ E k '' Metric.thickening (ρ k) step3GuideAxis, inv k y ∈ Metric.thickening (ρ k) step3GuideAxis) ∧
        (∀ s : ℝ, E k (step3GuideAxisParam s) = step3GuideArcPt S X k s) ∧
        (∀ z ∈ Metric.thickening (ρ k) step3GuideAxis,
          E k z ∈ Set.range (S.sph (pair k)).core ↔ z 0=0 ∧ z 1=0)) := by
  classical
  obtain ⟨V,hVo,hKV,hVsub,hVcomp,hVpw,hVlf⟩ := step3_exists_compact_disjoint_neighborhoods
    (step3GuideArcImage S X) O (step3GuideArcImage_compact S X) (step3GuideArcImage_nonempty S X)
    (step3GuideArcImage_pairwise S X) (step3GuideArcImage_locallyFinite S X hfin) hO hKO
  have hex (k : χ) : ∃ (ρ : ℝ) (E : Euc4 → M) (inv : M → Euc4),
      0<ρ ∧ ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E ∧
      Set.InjOn E (Metric.thickening ρ step3GuideAxis) ∧
      (∀ z ∈ Metric.thickening ρ step3GuideAxis,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)) ∧
      E '' Metric.thickening ρ step3GuideAxis ⊆ V k ∧
      IsOpen (E '' Metric.thickening ρ step3GuideAxis) ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (E '' Metric.thickening ρ step3GuideAxis) ∧
      (∀ z ∈ Metric.thickening ρ step3GuideAxis, inv (E z)=z) ∧
      (∀ y ∈ E '' Metric.thickening ρ step3GuideAxis, E (inv y)=y) ∧
      (∀ y ∈ E '' Metric.thickening ρ step3GuideAxis, inv y ∈ Metric.thickening ρ step3GuideAxis) ∧
      (∀ s : ℝ, E (step3GuideAxisParam s) = step3GuideArcPt S X k s) ∧
      (∀ z ∈ Metric.thickening ρ step3GuideAxis,
        E z ∈ Set.range (S.sph (pair k)).core ↔ z 0=0 ∧ z 1=0) := by
    let φ := stripChartDiffeo_S3 (X.radius (pair k)) (X.radius_pos (pair k)) (X.map (pair k)) (X.height k) false
    have heq (s : ℝ) :
        (⟨sphereReflectTo (X.north (pair k)) (sphereS2HemispherePlus (φ (WithLp.toLp 2 ![s,(0:ℝ)]))),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = X.arcPt k s := by
      apply Subtype.ext
      simp [φ,stripChartDiffeo_S3,stage3ArcAffine,Step3SphereArcStrips5D.arcPt,Step3SphereArcStrips5D.chartParam]
    have hmap (s : ℝ) : (S.sph (pair k)).extMap (sphereReflectTo (X.north (pair k))
        (sphereS2HemispherePlus (φ (WithLp.toLp 2 ![s,(0:ℝ)]))),0) = step3GuideArcPt S X k s := by
      change _ = (S.sph (pair k)).core (X.arcPt k s)
      rw [← heq s]
      exact (S.sph (pair k)).extMap_eq ⟨sphereReflectTo (X.north (pair k))
        (sphereS2HemispherePlus (φ (WithLp.toLp 2 ![s,(0:ℝ)]))),
        sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ ⟨0,mem_closedBall_self zero_le_one⟩
    have hg := exists_step3GuideTube_4d (S.sph (pair k)) (S.sph_inj (pair k)) (S.sph_bij (pair k))
      (X.north (pair k)) φ (stripChartDiffeo_S3_contDiff (X.radius_pos (pair k)) (X.map_cd (pair k)) (X.height k) false)
      (stripChartDiffeo_S3_symm_contDiff (X.radius_pos (pair k)) (X.map_inv_cd (pair k)) (X.height k) false)
      (hVo k) (fun s hs => by rw [hmap]; exact hKV k ⟨s,hs,rfl⟩)
    simpa only [hmap] using hg
  choose ρ E inv hρ using hex
  exact ⟨V,ρ,E,inv,hVcomp,hVpw,hVlf,hVsub,hρ⟩

end
#print axioms exists_step3GuideTubeFamily_4d
end Poincare4DModern.Outer
