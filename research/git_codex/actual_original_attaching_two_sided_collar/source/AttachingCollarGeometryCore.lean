import AttachingCollarRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAttachingCollar
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualOriginalFootCell
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {f g d : ℂ → X} {A B S R : Set ℂ} {U : Set X} {x y center : ℂ} {q : X}
  {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U} {right : Bool}
  (P : IsolatedMixedPlumbing f g A B x y q)
  (A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
    P.plumbing.radius P.plumbing.normalForm.radius right)
  (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood center
    P.plumbing.radius P.plumbing.normalForm.radius right)
  (K : FootProductReparam E) (Q : FootCellAttachment P E K) (O : FootResidualOverlap A E K)
  (L : AttachingCollarRoom P A E K Q O)

omit [T2Space X]

lemma collar_chart_identity (p : CollarParameters L.eps L.eta) :
    P.plumbing.normalForm.chart (actualCollarMap K L.eps L.eta p)=
      (outputNormalization right).symm
        (((P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ),centerNormal E p.2.2.val) := by
  rw [actualCollarMap,K.chart_product _ (L.source_domain p)]
  simp [collarSource,standardFootProduct]

lemma collar_normalized_identity (p : CollarParameters L.eps L.eta) :
    outputNormalization right (P.plumbing.normalForm.chart (actualCollarMap K L.eps L.eta p))=
      ((((P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ)),centerNormal E p.2.2.val) := by
  rw [collar_chart_identity P A E K Q O L p,ContinuousLinearEquiv.apply_symm_apply]

lemma collar_zero_core (u : Circle) (t : Icc (-L.eps) L.eps) :
    actualCollarMap K L.eps L.eta (u,t,⟨0,mem_closedBall_self L.eta_pos.le⟩)=
      d (center+(P.plumbing.radius+(t:ℝ))*(u:ℂ)) :=
  K.ambient_zero _ (L.source_domain (u,t,⟨0,mem_closedBall_self L.eta_pos.le⟩)).1

lemma collar_old_torus_mark (u : Circle) (w : closedBall (0:ℂ) L.eta) :
    actualCollarMap K L.eps L.eta (u,⟨0,⟨neg_nonpos.mpr L.eps_pos.le,L.eps_pos.le⟩⟩,w)=
      markedFootMap K Q.delta (u,⟨w.val,closedBall_subset_closedBall L.eta_lt_cut.le w.property⟩) := by
  simp [actualCollarMap,collarSource,markedFootMap]

lemma collar_cell_iff (p : CollarParameters L.eps L.eta) :
    actualCollarMap K L.eps L.eta p∈mixedCell P ↔ (p.2.1:ℝ)≤0 := by
  have hNorm := collar_radial_norm center P.plumbing.radius (p.2.1:ℝ)
    (L.radial_pos _ p.2.1.property) p.1
  constructor
  · intro hc
    have hpre : collarSource center P.plumbing.radius L.eps L.eta p∈
        cutSource K Q.delta ∩ (F.H ∘ K.K) ⁻¹' mixedCell P := ⟨L.source_cut p,hc⟩
    rw [Q.cell_preimage] at hpre
    have hbound := hpre.1
    rw [mem_closedBall,dist_eq_norm] at hbound
    change ‖center+(P.plumbing.radius+(p.2.1:ℝ))*(p.1:ℂ)-center‖≤P.plumbing.radius at hbound
    rw [hNorm] at hbound
    linarith
  · intro ht
    have hpre : collarSource center P.plumbing.radius L.eps L.eta p∈
        cutSource K Q.delta ∩ (F.H ∘ K.K) ⁻¹' mixedCell P := by
      rw [Q.cell_preimage]
      refine ⟨?_,(L.source_cut p).2⟩
      rw [mem_closedBall,dist_eq_norm]
      change ‖center+(P.plumbing.radius+(p.2.1:ℝ))*(p.1:ℂ)-center‖≤P.plumbing.radius
      rw [hNorm]
      linarith
    exact hpre.2

lemma collar_frontier_iff (p : CollarParameters L.eps L.eta) :
    actualCollarMap K L.eps L.eta p∈frontier (mixedCell P) ↔ (p.2.1:ℝ)=0 := by
  have hNorm := collar_radial_norm center P.plumbing.radius (p.2.1:ℝ)
    (L.radial_pos _ p.2.1.property) p.1
  constructor
  · intro hc
    have hpre : collarSource center P.plumbing.radius L.eps L.eta p∈
        cutSource K Q.delta ∩ (F.H ∘ K.K) ⁻¹' frontier (mixedCell P) := ⟨L.source_cut p,hc⟩
    rw [Q.frontier_preimage] at hpre
    have hbound := hpre.1
    rw [mem_sphere,dist_eq_norm] at hbound
    change ‖center+(P.plumbing.radius+(p.2.1:ℝ))*(p.1:ℂ)-center‖=P.plumbing.radius at hbound
    rw [hNorm] at hbound
    linarith
  · intro ht
    have hpre : collarSource center P.plumbing.radius L.eps L.eta p∈
        cutSource K Q.delta ∩ (F.H ∘ K.K) ⁻¹' frontier (mixedCell P) := by
      rw [Q.frontier_preimage]
      refine ⟨?_,(L.source_cut p).2⟩
      rw [mem_sphere,dist_eq_norm]
      change ‖center+(P.plumbing.radius+(p.2.1:ℝ))*(p.1:ℂ)-center‖=P.plumbing.radius
      rw [hNorm,ht,add_zero]
    exact hpre.2

lemma collar_frontier_range : range (actualCollarMap K L.eps L.eta) ∩ frontier (mixedCell P)=
    range (markedFootMap K L.eta) := by
  apply Subset.antisymm
  · rintro z ⟨⟨p,rfl⟩,hf⟩
    have ht := (collar_frontier_iff P A E K Q O L p).mp hf
    refine ⟨(p.1,p.2.2),?_⟩
    change F.H (K.K (center+P.plumbing.radius*(p.1:ℂ),p.2.2.val))=
      F.H (K.K (center+(P.plumbing.radius+(p.2.1:ℝ))*(p.1:ℂ),p.2.2.val))
    simp [ht]
  · rintro z ⟨⟨u,w⟩,rfl⟩
    let p : CollarParameters L.eps L.eta :=
      (u,⟨0,⟨neg_nonpos.mpr L.eps_pos.le,L.eps_pos.le⟩⟩,w)
    have hEq : actualCollarMap K L.eps L.eta p=markedFootMap K L.eta (u,w) := by
      simp [p,actualCollarMap,collarSource,markedFootMap]
    refine ⟨⟨p,hEq⟩,?_⟩
    rw [←hEq]
    exact (collar_frontier_iff P A E K Q O L p).mpr rfl

end Poincare4D.ActualOriginalAttachingCollar
