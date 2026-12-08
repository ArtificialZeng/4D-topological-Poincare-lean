import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DualExcision4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerGeometry4D

/-! A donor patch about the actual protected Stage 3 pole and the
local obstruction to replacing that patch by a continuous disk. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private inward_zero from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerGeometry4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η δ : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r η K ι}

/-- A disk in the sphere parameter space centered at the specified pole. -/
def cdxAstra25_poleDisk (p : SphereS2) (ρ : ℝ) (u : ClosedD2) : SphereS2 :=
  ⟨sphereReflectTo p (sphereS2HemispherePlus (ρ • u.1)),
    sphereReflectTo_mem_sphere p (sphereS2HemispherePlus_mem_sphere _)⟩

/-- In any neighborhood of its diagonal protected intersection, the donor
contains an embedded disk that meets the protected core only at its center.
Its rim forces an interior protected hit for every continuous filling in
the indicated open coordinate neighborhood. -/
theorem cdxAstra25_stage3_pole_meridian
    (S : Stage3CleanDualOutput P δ) (i : ι) :
    ∃ (x : ClosedD2) (p : SphereS2), (S.F' i).core x = (S.G' i).core p ∧
      ∀ V : Set M, IsOpen V → (S.G' i).core p ∈ V →
      ∃ (U : Set M) (ρ : ℝ) (D : C(ClosedD2,M)),
        0 < ρ ∧ Topology.IsEmbedding (cdxAstra25_poleDisk p ρ) ∧
        (∀ u, D u = (S.G' i).core (cdxAstra25_poleDisk p ρ u)) ∧
        IsOpen U ∧ U ⊆ V ∧ Set.range D ⊆ U ∧ Topology.IsEmbedding D ∧
        D ⟨0,mem_closedBall_self zero_le_one⟩ = (S.G' i).core p ∧
        Set.range D ⊆ Set.range (S.G' i).core ∧
        (∀ u : ClosedD2, D u ∈ Set.range (S.F' i).core ↔ u.1 = 0) ∧
        ∀ f : C(ClosedD2,M), Set.range f ⊆ U →
          (∀ u : ClosedD2, ‖u.1‖ = 1 → f u = D u) →
          ∃ u : ClosedD2, ‖u.1‖ < 1 ∧ f u ∈ Set.range (S.F' i).core := by
  obtain ⟨x,p,hp⟩ := S.geom_dual_diag i
  refine ⟨x,p,hp,?_⟩
  intro V hVo hpV
  let g := discCoreMap4D (S.F' i)
  let h (v : Euc 2) := (S.G' i).extMap (sphereReflectTo p (sphereS2HemispherePlus v),0)
  have hx : x.1 ∈ OpenD2 := by
    by_contra hout
    exact Set.disjoint_left.mp (S.G'_disj_bdy i i) ((S.G' i).range_core_subset ⟨p,rfl⟩)
      (hp ▸ swarmW03_core_mem_boundary_of_not_open (S.F' i) x hout)
  have hnorth : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
    ext j; fin_cases j <;> simp [sphereS2HemispherePlus,stereoDenom,northPoleS2]
  have hzero : h 0 = (S.G' i).core p := by
    dsimp only [h]
    rw [hnorth,sphereReflectTo_northPole]
    exact (S.G' i).extMap_eq p ⟨0,mem_closedBall_self zero_le_one⟩
  have he : g x.1 = h 0 := (discCoreMap4D_eq_core _ x).trans (hp.trans hzero.symm)
  have hpx : g x.1 = (S.G' i).core p := (discCoreMap4D_eq_core _ x).trans hp
  let e := chartAt Euc4 (g x.1)
  have hex : g x.1 ∈ e.source := mem_chart_source _ _
  have hey : h 0 ∈ e.source := he ▸ hex
  have h₁ := swarmW03_contMDiff_discCoreMap4D (S.F' i)
  have h₂ : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ h := (S.G' i).contMDiff_extMap.comp
    ((((contDiff_sphereReflectTo p).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff)
  have he_cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Euc4)) (n := ∞) _)
  let V₁ := OpenD2 ∩ g ⁻¹' e.source
  let V₂ := h ⁻¹' e.source
  have h1o : IsOpen V₁ := isOpen_ball.inter (e.open_source.preimage h₁.continuous)
  have h2o : IsOpen V₂ := e.open_source.preimage h₂.continuous
  have h₁cd : ContDiffOn ℝ ∞ (e ∘ g) V₁ := contMDiffOn_iff_contDiffOn.mp
    (he_cd.comp h₁.contMDiffOn (fun _ hv => hv.2))
  have h₂cd : ContDiffOn ℝ ∞ (e ∘ h) V₂ := contMDiffOn_iff_contDiffOn.mp
    (he_cd.comp h₂.contMDiffOn (fun _ hv => hv))
  let W := e.target ∩ e.symm ⁻¹' V
  have hW : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target hVo
  have hw : e (g x.1) ∈ W := ⟨e.map_source hex,by
    change e.symm (e (g x.1)) ∈ V
    rw [e.left_inv hex,hpx]
    exact hpV⟩
  have htr : IsTransverseAt (e ∘ g) (e ∘ h) x.1 0 := fun _ => S.geom_dual_transverse i x p hp he
  obtain ⟨ph,R,hR,_,_,hsrc,_,himage,hA,hB⟩ := exists_euc4_smooth_transverse_straightening
    h1o h2o h₁cd h₂cd (show x.1 ∈ V₁ from ⟨hx,hex⟩) hey (congrArg e he) htr hW hw
  let L := ph.trans e.symm
  let B := Metric.closedBall (0 : Euc4) R
  let U := L '' Metric.ball (0 : Euc4) R
  have hs (z : Euc4) (hz : z ∈ B) : z ∈ L.source :=
    ⟨hsrc hz,(himage ⟨z,hz,rfl⟩).1⟩
  have ho : IsOpen U := L.isOpen_image_of_subset_source isOpen_ball
    (fun z hz => hs z (Metric.ball_subset_closedBall hz))
  have hUV : U ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact (himage ⟨z,Metric.ball_subset_closedBall hz,rfl⟩).2
  let ρ := R/2
  have hρ : 0 < ρ := half_pos hR
  let b (u : ClosedD2) := euc2ProdToEuc4 (0,ρ • u.1)
  have hb (u : ClosedD2) : b u ∈ Metric.ball (0 : Euc4) R := by
    apply mem_ball_zero_iff.mpr
    have h0 : euc2ProdToEuc4 ((0 : Euc 2),(0 : Euc 2)) = 0 := by ext j; fin_cases j <;> rfl
    have hnorm := norm_euc2ProdToEuc4_sub_le 0 (ρ • u.1) 0 0
    rw [h0,sub_zero,sub_self,sub_zero,norm_zero,zero_add,norm_smul,Real.norm_of_nonneg hρ.le] at hnorm
    exact hnorm.trans_lt ((mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp u.2)).trans_lt (half_lt_self hR))
  have hb' (u : ClosedD2) : b u ∈ B := Metric.ball_subset_closedBall (hb u)
  have bc : Continuous b := continuous_euc2ProdToEuc4.comp
    (continuous_const.prodMk (continuous_subtype_val.const_smul ρ))
  let D : C(ClosedD2,M) := ⟨fun u => L (b u),L.continuousOn.comp_continuous bc (fun u => hs _ (hb' u))⟩
  have dinj : Function.Injective D := by
    intro u v huv
    have hc := L.injOn (hs _ (hb' u)) (hs _ (hb' v)) huv
    have hpair := congrArg euc4ToEuc2Prod hc
    simp only [b,euc4ToEuc2Prod_euc2ProdToEuc4] at hpair
    exact Subtype.ext (smul_right_injective _ hρ.ne' (congrArg Prod.snd hpair))
  have agree (u : ClosedD2) : D u = (S.G' i).core (cdxAstra25_poleDisk p ρ u) := by
    obtain ⟨hv,heq⟩ := hB (b u) (hb' u) ⟨rfl,rfl⟩
    have hproj : projRight (rfl : 2+2=4) (b u) = ρ • u.1 := by
      ext k; fin_cases k <;> rfl
    rw [zero_add,hproj] at hv heq
    change e.symm (ph (b u)) = _
    rw [heq]
    exact (e.left_inv hv).trans ((S.G' i).extMap_eq (cdxAstra25_poleDisk p ρ u)
      ⟨0,mem_closedBall_self zero_le_one⟩)
  let o : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have hDo : D o = (S.G' i).core p := by
    rw [agree]
    congr 1
    apply Subtype.ext
    change sphereReflectTo p (sphereS2HemispherePlus (ρ • (0 : Euc 2))) = p.1
    rw [smul_zero,hnorth,sphereReflectTo_northPole]
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hpatch : Continuous (cdxAstra25_poleDisk p ρ) :=
    (((contDiff_sphereReflectTo p).continuous.comp contDiff_sphereS2HemispherePlus.continuous).comp
      (continuous_subtype_val.const_smul ρ)).subtype_mk _
  have hpinj : Function.Injective (cdxAstra25_poleDisk p ρ) := by
    intro u v huv
    exact dinj ((agree u).trans ((congrArg (S.G' i).core huv).trans (agree v).symm))
  refine ⟨U,ρ,D,hρ,(hpatch.isClosedEmbedding hpinj).isEmbedding,agree,ho,hUV,?_,
    (D.continuous.isClosedEmbedding dinj).isEmbedding,hDo,?_,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨b u,hb u,rfl⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨_,(agree u).symm⟩
  · intro u
    constructor
    · rintro ⟨w,hw⟩
      have htp := (S.geom_dual_diag_unique i w x _ p (hw.trans (agree u)) hp).2
      have huv : u = o := dinj ((agree u).trans ((congrArg (S.G' i).core htp).trans hDo.symm))
      exact congrArg Subtype.val huv
    · intro hzero'
      have huo : u = o := Subtype.ext hzero'
      exact ⟨x,huo ▸ hp.trans hDo.symm⟩
  · intro f hf hbd
    have hfT (u : ClosedD2) : f u ∈ L.target := by
      obtain ⟨z,hz,heq⟩ := hf ⟨u,rfl⟩
      exact heq ▸ L.map_source (hs _ (Metric.ball_subset_closedBall hz))
    let lift (u : ClosedD2) := L.symm (f u)
    have hl : Continuous lift := L.continuousOn_symm.comp_continuous f.continuous hfT
    have hlB (u : ClosedD2) : lift u ∈ B := by
      obtain ⟨z,hz,heq⟩ := hf ⟨u,rfl⟩
      change L.symm (f u) ∈ B
      rw [← heq,L.left_inv (hs _ (Metric.ball_subset_closedBall hz))]
      exact Metric.ball_subset_closedBall hz
    let N (u : ClosedD2) := -euc4SndCLM (lift u)
    have hN : Continuous N := (euc4SndCLM.continuous.comp hl).neg
    have hnb (u : ClosedD2) (hu : ‖u.1‖ = 1) : N u = (-ρ) • u.1 := by
      change -euc4SndCLM (L.symm (f u)) = _
      rw [hbd u hu]
      change -euc4SndCLM (L.symm (L (b u))) = _
      rw [L.left_inv (hs _ (hb' u)),neg_smul]
      exact congrArg Neg.neg (congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 _))
    obtain ⟨u,hu,hzero'⟩ := inward_zero N hN (fun u hu => ⟨-ρ,neg_lt_zero.mpr hρ,hnb u hu⟩)
    have hn : euc4SndCLM (lift u) = 0 := neg_eq_zero.mp hzero'
    have hplane : lift u ∈ PlaneA :=
      ⟨congrArg (fun z : Euc 2 => z 0) hn,congrArg (fun z : Euc 2 => z 1) hn⟩
    obtain ⟨hw,hw'⟩ := hA (lift u) (hlB u) hplane
    let w : ClosedD2 := ⟨x.1 + projLeft (rfl : 2+2=4) (lift u), Metric.ball_subset_closedBall hw.1⟩
    have hhit : L (lift u) = g w.1 := by
      change e.symm (ph (lift u)) = g w.1
      rw [hw']
      exact e.left_inv hw.2
    exact ⟨u,hu,w,(discCoreMap4D_eq_core _ w).symm.trans (hhit.symm.trans (L.right_inv (hfT u)))⟩

/-- The same meridian bounds the opposite donor patch with positive normal
width at the original control radius. That filling has a strict interior
point outside the coordinate neighborhood detecting its local linking. -/
theorem cdxAstra25_pole_meridian_complementary_filling
    (S : Stage3CleanDualOutput P δ) (i : ι) :
    ∃ (x : ClosedD2) (p : SphereS2), (S.F' i).core x = (S.G' i).core p ∧
      ∀ V : Set M, IsOpen V → (S.G' i).core p ∈ V →
        ∃ (U : Set M) (ρ : ℝ) (hρ : 0 < ρ),
          let a := puncturedSphereCap p hρ
          let F := (S.G' i).core.comp a
          let rim := fun u => (S.G' i).core (cdxAstra25_poleDisk p ρ u)
          IsOpen U ∧ U ⊆ V ∧ Set.range rim ⊆ U ∧
          (∀ u : ClosedD2, ‖u.1‖ = 1 → F u = rim u) ∧
          (∀ f : C(ClosedD2,M), Set.range f ⊆ U →
            (∀ u : ClosedD2, ‖u.1‖ = 1 → f u = rim u) →
            ∃ u : ClosedD2, ‖u.1‖ < 1 ∧ f u ∈ Set.range (S.F' i).core) ∧
          (∃ u : ClosedD2, ‖u.1‖ < 1 ∧ F u ∉ U) ∧
          HasControlDiameter r δ (Set.range F) ∧
          ∃ e > (0 : ℝ),
            let tube := (S.G' i).framing '' (Set.range a ×ˢ {v : ClosedD2 | ‖v.1‖ < e})
            Disjoint tube (stage3WhitneyObstacle P S.F') ∧ HasControlDiameter r δ tube := by
  obtain ⟨x,p,hpole,hlocal⟩ := cdxAstra25_stage3_pole_meridian S i
  refine ⟨x,p,hpole,?_⟩
  intro V hopen hpV
  obtain ⟨U,ρ,D,hρ,_,hD,hU,hUV,hrange,_,_,_,_,hfill⟩ := hlocal V hopen hpV
  refine ⟨U,ρ,hρ,?_⟩
  intro a F rim
  have hR (u : ClosedD2) : rim u = D u := (hD u).symm
  have hrim (u : ClosedD2) (hu : ‖u.1‖ = 1) : F u = rim u := by
    let z : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hu⟩
    apply congrArg (S.G' i).core
    exact Subtype.ext (puncturedSphereCap_boundary p hρ z)
  obtain ⟨p',hpre,hwidth⟩ := cdxAstra25_dual_retained_width_iff S i
  have hp' : p ∈ (S.G' i).core ⁻¹' stage3WhitneyObstacle P S.F' :=
    Or.inr (mem_iUnion.mpr ⟨i,x,hpole⟩)
  rw [hpre,mem_singleton_iff] at hp'
  subst p'
  have ha : p ∉ Set.range a := fun ⟨u,hu⟩ => puncturedSphereCap_avoids_pole p hρ u hu
  obtain ⟨e,he,hclear⟩ := (hwidth _ (isCompact_range a.continuous)).mp ha
  have hglobal (u : ClosedD2) : F u ∉ stage3WhitneyObstacle P S.F' :=
    hclear _ ⟨u,rfl⟩ ⟨0,mem_closedBall_self zero_le_one⟩ (by simpa using he)
  have hloc (f : C(ClosedD2,M)) (hf : Set.range f ⊆ U)
      (hb : ∀ u : ClosedD2, ‖u.1‖ = 1 → f u = rim u) :=
    hfill f hf fun u hu => (hb u hu).trans (hD u).symm
  refine ⟨hU,hUV,?_,hrim,hloc,?_,(S.G'_small i).mono ?_,e,he,?_,
    (S.G'_small i).mono (Set.image_subset_range _ _)⟩
  · rintro _ ⟨u,rfl⟩
    rw [hR u]
    exact hrange ⟨u,rfl⟩
  · by_contra! hstay
    have hf : Set.range F ⊆ U := by
      rintro _ ⟨u,rfl⟩
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp u.2) with hu | hu
      · exact hstay u hu
      · rw [hrim u hu,hR u]
        exact hrange ⟨u,rfl⟩
    obtain ⟨u,_,hit⟩ := hloc F hf hrim
    exact hglobal u (Or.inr (mem_iUnion.mpr ⟨i,hit⟩))
  · rintro _ ⟨u,rfl⟩
    exact (S.G' i).range_core_subset ⟨a u,rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨w,v⟩,⟨hw,hv⟩,rfl⟩
    exact hclear w hw v hv

#print axioms cdxAstra25_poleDisk
#print axioms cdxAstra25_stage3_pole_meridian
#print axioms cdxAstra25_pole_meridian_complementary_filling
end Poincare4DModern.Core
