import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RootCompression4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Rebuild the actual first surface at the inward seam using the
literal radial cut. The torus maps and all attaching-region maps are
retained, not reconstructed by an abstract classification theorem. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold
open private isCompact_modelPuncturedTorus4D from Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D

section Root
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

set_option maxHeartbeats 0 in
theorem swarm_exists_rerooted_surface_stage
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1/4)
    (hnew : ∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
      ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1/2-2*δ)
    (b : FramedDiskBoundary M OG.obstacleW)
    (hb : ∀ p : attachingRegion, b.map p = (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (Q.diskReparam k ((1/2-δ : ℝ) • p.1.1.1),p.1.2.1))) :
    ∃ (S' : SmoothModelSurfaceStage4D b)
      (hG : S'.toThickened.genus = (G_W k).stage1.toThickened.genus),
      S'.toThickened.thickening = swarmRerootedRootCarrier Q k (1/2-δ) ∧
      (∀ j p, (S'.toThickened.basisA (j.cast hG.symm)).map p = ((G_W k).stage1.toThickened.basisA j).map p) ∧
      (∀ j p, (S'.toThickened.basisB (j.cast hG.symm)).map p = ((G_W k).stage1.toThickened.basisB j).map p) := by
  classical
  let S := (G_W k).stage1
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  let a := 1/2-2*δ
  let s := 1/2-δ
  have ha : 0 < a := by dsimp [a]; linarith
  have has : a < s := by dsimp [a,s]; linarith
  have hs : s < 1 := by dsimp [s]; linarith
  obtain ⟨H,hHcd,hHicd,hHfix,hHp,hHb,hHC,hHO⟩ := swarm_exists_root_cut_reparam Q k hδ hδq hnew
  let d := Q.diskReparam k
  let c : Fin g → Euc2 := punctureCenter g
  let rad : ℝ := punctureRadius g
  have hr : 0 < rad := punctureRadius_pos hg
  have hc_in : ∀ j, ‖c j‖ + rad < 1 := fun j => (punctureCenter_norm_add_radius_lt_quarter hg j).trans (by norm_num)
  have hc_half : ∀ j, ‖c j‖ + rad ≤ 1/2 := fun j => (punctureCenter_norm_add_radius_lt_quarter hg j).le.trans (by norm_num)
  have hc_disj : Pairwise fun i j : Fin g => rad+rad < ‖c i-c j‖ := by
    intro i j hij
    have h := punctureCenter_sep hg hij
    change _ < _
    dsimp [rad,c]
    rw [show punctureRadius g = 1/(16*(g:ℝ)) from rfl] at *
    have hg' : (0:ℝ) < g := by exact_mod_cast (by omega : 0 < g)
    linarith [div_pos (by norm_num : (0:ℝ)<1) (by positivity : 0 < 16*(g:ℝ))]
  have hHCsub : H '' ClosedD2 ⊆ ClosedD2 := by
    rw [hHC,← Q.diskReparam_closed k]
    exact image_mono (closedBall_subset_closedBall hs.le)
  have hCut (u : Euc2) : u ∈ H '' ClosedD2 ↔ ‖d.symm u‖ ≤ s := by
    rw [hHC]
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [d.symm_apply_apply]
      exact mem_closedBall_zero_iff.mp hv
    · intro hu
      exact ⟨d.symm u,mem_closedBall_zero_iff.mpr hu,d.apply_symm_apply u⟩
  have hCutOpen (u : Euc2) : u ∈ H '' OpenD2 ↔ ‖d.symm u‖ < s := by
    rw [hHO]
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [d.symm_apply_apply]
      exact mem_ball_zero_iff.mp hv
    · intro hu
      exact ⟨d.symm u,mem_ball_zero_iff.mpr hu,d.apply_symm_apply u⟩
  have hHpunc (j : Fin g) (u : Euc2) : rad ≤ ‖H u-c j‖ ↔ rad ≤ ‖u-c j‖ := by
    constructor
    · intro h
      by_contra! hlt
      rw [(hHp j u hlt.le).1] at h
      linarith
    · intro h
      by_contra! hlt
      have hh := (hHp j (H u) hlt.le).2
      rw [H.symm_apply_apply] at hh
      rw [← hh] at hlt
      linarith
  have hHstrict (j : Fin g) (u : Euc2) : rad < ‖H u-c j‖ ↔ rad < ‖u-c j‖ := by
    constructor
    · intro h
      by_contra! hlt
      rw [(hHp j u hlt).1] at h
      linarith
    · intro h
      by_contra! hlt
      have hh := (hHp j (H u) hlt).2
      rw [H.symm_apply_apply] at hh
      rw [← hh] at hlt
      linarith
  let L : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (H (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)
  let I : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (H.symm (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)
  have hIL : LeftInverse I L := by
    intro z
    simp only [I,L,euc4ToEuc2Prod_euc2ProdToEuc4,H.symm_apply_apply]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hLcd : ContDiff ℝ ∞ L := euc2ProdToEuc4CLM.contDiff.comp
    ((hHcd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hIcd : ContDiff ℝ ∞ I := euc2ProdToEuc4CLM.contDiff.comp
    ((hHicd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hLbij (x : Euc4) : Function.Bijective (fderiv ℝ L x) := by
    have hder : fderiv ℝ I (L x) ∘L fderiv ℝ L x = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp x (hIcd.differentiable (by simp) _) (hLcd.differentiable (by simp) _)]
      rw [show I ∘ L = id from funext hIL,fderiv_id]
    have hi : Function.Injective (fderiv ℝ L x) := by
      intro u v he
      have hh := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f u) hder
      have hh' := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v) hder
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hh hh'
      rw [← hh,he,hh']
    exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  let F := S.baseMap ∘ L
  let UF := L ⁻¹' S.baseOpenDom
  have hUF : IsOpen UF := S.isOpen_baseOpenDom.preimage hLcd.continuous
  have hFcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F UF :=
    S.contMDiffOn_baseMap.comp hLcd.contMDiff.contMDiffOn (fun _ hx => hx)
  have hFbij (x : Euc4) (hx : x ∈ UF) : Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x) := by
    have hdiff : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (L x)) ∘ S.baseMap) (L x) := by
      have h1 := S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hx)
      have h2 : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (chartAt Euc4 (S.baseMap (L x))) (S.baseMap (L x)) :=
        contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.baseMap (L x)) ∘ S.baseMap) ∘ L) x)
    rw [fderiv_comp x hdiff (hLcd.differentiable (by simp) _)]
    exact (S.bij_fderiv_baseMap _ hx).comp (hLbij x)
  let PD := puncturedDiscBase g hg
  let Cut : Set StandardHandle := PD ∩ {p : StandardHandle | ‖d.symm p.1.1‖ ≤ s}
  have hLimage : L '' (handleToEuc4 '' PD) = handleToEuc4 '' Cut := by
    ext x
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      have hHmem : H p.1.1 ∈ H '' ClosedD2 := mem_image_of_mem _ p.1.2
      let q : StandardHandle := (⟨H p.1.1,hHCsub hHmem⟩,p.2)
      refine ⟨q,⟨fun j => (hHpunc j _).mpr (hp j),(hCut _).mp hHmem⟩,?_⟩
      simp [L,handleToEuc4,q]
    · rintro ⟨q,⟨hq,hqcut⟩,rfl⟩
      obtain ⟨u,hu,he⟩ := (hCut _).mpr hqcut
      let p : StandardHandle := (⟨u,hu⟩,q.2)
      have hp : p ∈ PD := fun j => (hHpunc j u).mp (he.symm ▸ hq j)
      exact ⟨_,⟨p,hp,rfl⟩,by simp [L,handleToEuc4,p,he]⟩
  have hFimage : F '' (handleToEuc4 '' PD) = S.baseMap '' (handleToEuc4 '' Cut) := by
    rw [show F = S.baseMap ∘ L from rfl,image_comp,hLimage]
  have hLsub : MapsTo L (handleToEuc4 '' PD) (handleToEuc4 '' PD) := by
    intro x hx
    exact image_mono inter_subset_left (hLimage ▸ mem_image_of_mem _ hx)
  have hFdom : handleToEuc4 '' PD ⊆ UF := fun x hx => S.base_subset_dom (hLsub hx)
  have hFinj : InjOn F (handleToEuc4 '' PD) :=
    fun _ hx _ hy he => hIL.injective (S.injOn_base (hLsub hx) (hLsub hy) he)
  have hFK : Disjoint (F '' (handleToEuc4 '' PD)) OG.obstacleW := by
    exact S.toThickened.disjoint_K.mono_left (by
      rw [hFimage,S.thickening_eq]; exact (image_mono (image_mono inter_subset_left)).trans subset_union_left)
  have hFb (p : attachingRegion) : F (handleToEuc4 p.1) = b.map p := by
    rw [hb]
    simp only [F,Function.comp_apply,L,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,hHb _ p.2]
    rfl
  have hSeamFix (j : Fin g) (p : StandardHandle) (hp : p ∈ punctureSeam g j) :
      F (handleToEuc4 p) = S.baseMap (handleToEuc4 p) := by
    simp only [F,Function.comp_apply,L,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,(hHp j _ hp.le).1]
  have hSeamCut (j : Fin g) : punctureSeam g j ⊆ Cut := by
    intro p hp
    refine ⟨punctureSeam_subset_puncturedDiscBase hg j hp,?_⟩
    have h := hnew j (d.symm p.1.1) (by simpa [d] using hp.le)
    exact h.le.trans has.le
  have hInter (j : Fin g) :
      (F '' (handleToEuc4 '' PD)) ∩ (S.torusMap j '' modelPuncturedTorus4D) =
        F '' (handleToEuc4 '' punctureSeam g j) := by
    have hSeamEq : F '' (handleToEuc4 '' punctureSeam g j) =
        S.baseMap '' (handleToEuc4 '' punctureSeam g j) := by
      exact image_congr (by rintro _ ⟨p,hp,rfl⟩; exact hSeamFix j p hp)
    rw [hSeamEq,hFimage]
    refine Subset.antisymm ?_ ?_
    · rw [← S.base_inter_torus j]
      exact inter_subset_inter_left _ (image_mono (image_mono inter_subset_left))
    · intro x hx
      have ht := (S.base_inter_torus j).symm ▸ hx
      exact ⟨image_mono (image_mono (hSeamCut j)) hx,ht.2⟩
  have htorK (j : Fin g) : Disjoint (S.torusMap j '' modelPuncturedTorus4D) OG.obstacleW :=
    S.toThickened.disjoint_K.mono_left (by rw [S.thickening_eq]; exact (subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right)
  have hglue (j : Fin g) (p : attachingRegion) :
      F (handleToEuc4 (punctureSeamMap g hg j p)) =
      S.torusMap j (torusThickMap (S.seamParam j ⟨p.1.1.1,p.2⟩).1.1.1
        (S.seamParam j ⟨p.1.1.1,p.2⟩).1.2.1 p.1.2.1) := by
    rw [hSeamFix j _ (by
      change ‖c j + rad • p.1.1.1 - c j‖ = rad
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp p.2,mul_one])]
    exact S.seam_glue j p
  -- The open seam neighborhood avoids the removed closed radial shell
  -- and all other tori. In the retained root, its old base points are
  -- the same literal points because the reparametrization is identity
  -- on the full inner region.
  let Removed := S.baseMap '' (handleToEuc4 '' (PD ∩ {p : StandardHandle | a ≤ ‖d.symm p.1.1‖}))
  have hRemovedClosed : IsClosed Removed := by
    have hcl : IsClosed {p : StandardHandle | a ≤ ‖d.symm p.1.1‖} :=
      isClosed_le continuous_const (d.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).norm
    have hcp : IsCompact (PD ∩ {p : StandardHandle | a ≤ ‖d.symm p.1.1‖}) :=
      (isCompact_puncturedDiscBase g hg).inter_right hcl
    exact ((hcp.image (continuous_euc2ProdToEuc4.comp (continuous_subtype_val.prodMap continuous_subtype_val))).image_of_continuousOn
      (S.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans S.base_subset_dom))).isClosed
  have hopen (j : Fin g) (p : StandardHandle)
      (hp : p ∈ punctureSeam g j) (hv : (p.2 : Euc2) ∈ OpenD2) :
      ∃ V : Set M, IsOpen V ∧ F (handleToEuc4 p) ∈ V ∧
        V ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, rad < ‖q.1.1-c l‖})) ∪
          (S.torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' (punctureSeam g j ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})) := by
    let Other : Set M := ⋃ l ∈ ({l : Fin g | l ≠ j} : Set (Fin g)), S.torusMap l '' modelPuncturedTorus4D
    have hOther : IsClosed Other := (Set.toFinite _).isClosed_biUnion fun l _ =>
      (isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((S.contMDiffOn_torusMap l).continuousOn.mono (S.torus_subset_dom l))).isClosed
    let V := S.toThickened.intSet \ (Other ∪ Removed)
    have hpT : S.baseMap (handleToEuc4 p) ∈ S.torusMap j '' modelPuncturedTorus4D := by
      have hm : S.baseMap (handleToEuc4 p) ∈ S.baseMap '' (handleToEuc4 '' punctureSeam g j) := ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ((S.base_inter_torus j).symm ▸ hm).2
    refine ⟨V,S.toThickened.isOpen_intSet.sdiff (hOther.union hRemovedClosed),?_,?_⟩
    · rw [hSeamFix j p hp]
      refine ⟨?_,?_⟩
      · rw [S.intSet_eq]
        exact Or.inr (mem_iUnion.mpr ⟨j,_,⟨p,⟨hp,hv⟩,rfl⟩,rfl⟩)
      · rintro (ho | hrm)
        · obtain ⟨l,hlj,hl⟩ := mem_iUnion₂.mp ho
          exact disjoint_left.mp (S.torus_pw_disjoint hlj) hl hpT
        · obtain ⟨_,⟨q,⟨hq,hqn⟩,rfl⟩,he⟩ := hrm
          have he' := S.injOn_base ⟨q,hq,rfl⟩ ⟨p,punctureSeam_subset_puncturedDiscBase hg j hp,rfl⟩ he
          have hpq := (show Injective handleToEuc4 from by
            intro x y he
            have h := congrArg euc4ToEuc2Prod he
            simp only [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] at h
            exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))) he'
          rw [hpq] at hqn
          have h := hnew j (d.symm p.1.1) (by simpa [d] using hp.le)
          exact (not_le_of_gt h) hqn
    · rintro y ⟨hy,hn⟩
      rw [S.intSet_eq] at hy
      rcases hy with (⟨_,⟨q,⟨⟨hq1,hq2⟩,hq3⟩,rfl⟩,rfl⟩ | ht) | hseam
      · left; left
        have hqPD : q ∈ PD := fun l => (hq3 l).le
        have hqa : ‖d.symm q.1.1‖ < a := by
          by_contra! h
          exact hn (Or.inr ⟨_,⟨q,⟨hqPD,h⟩,rfl⟩,rfl⟩)
        refine ⟨_,⟨q,⟨⟨hq1,hq2⟩,hq3⟩,rfl⟩,?_⟩
        simp only [F,Function.comp_apply,L,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,(hHfix _ hqa.le).1]
      · obtain ⟨l,hl⟩ := mem_iUnion.mp ht
        by_cases hlj : l = j
        · subst l; exact Or.inl (Or.inr hl)
        · apply False.elim
          apply hn
          apply Or.inl
          refine mem_iUnion₂.mpr ⟨l,hlj,?_⟩
          rcases hl with ⟨z,⟨⟨⟨θ,φ⟩,v⟩,⟨h1,_⟩,rfl⟩,rfl⟩
          exact ⟨_,⟨((θ,φ),v),⟨torusPuncturedInt2D_subset h1,trivial⟩,rfl⟩,rfl⟩
      · obtain ⟨l,_,⟨q,⟨hq,hv⟩,rfl⟩,rfl⟩ := mem_iUnion.mp hseam
        by_cases hlj : l = j
        · subst l
          right
          exact ⟨_,⟨q,⟨hq,hv⟩,rfl⟩,hSeamFix j q hq⟩
        · apply False.elim
          apply hn
          apply Or.inl
          have hm : S.baseMap (handleToEuc4 q) ∈ S.baseMap '' (handleToEuc4 '' punctureSeam g l) := ⟨_,⟨q,hq,rfl⟩,rfl⟩
          exact mem_iUnion₂.mpr ⟨l,hlj,((S.base_inter_torus l).symm ▸ hm).2⟩
  let res := SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg c (fun _ => rad)
      (fun _ => hr) hc_in hc_disj F UF hUF hFcd hFbij hFdom hFinj hFK hFb
      S.torusMap S.torusOpenDom S.isOpen_torusOpenDom S.contMDiffOn_torusMap S.bij_fderiv_torusMap
      S.torus_subset_dom S.injOn_torus S.torus_pw_disjoint htorK S.seamParam hglue hInter hopen
  obtain ⟨hG,hth,hA,hB⟩ := res.2
  refine ⟨res.1,hG,?_,fun j p => (hA j p).trans (S.basisA_eq j p).symm,fun j p => (hB j p).trans (S.basisB_eq j p).symm⟩
  rw [hth]
  change F '' (handleToEuc4 '' PD) ∪ ⋃ j, S.torusMap j '' modelPuncturedTorus4D = _
  rw [hFimage]
  rfl

end Root
#print axioms swarm_exists_rerooted_surface_stage
end Poincare4DModern.Core
