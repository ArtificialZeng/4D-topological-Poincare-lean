import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ArchSignTransport5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PartnerDualClearance5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual oriented arch-hit pair on the attaching sphere, using its
embeddedness and a single oriented stereographic chart on the arch arc. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Smooth regular annular framed charts restrict to regular core
parametrizations at every point of either oriented hemisphere chart. -/
theorem step3_annularCoreChart_injective_deriv
    (g : AnnularCInfFramedSphere M ∅)
    (hreg : ∀ (w : SphereS2) (v : ClosedD2),Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (w,v)) ∘ annularSphereLocalFramedMap4D g w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (n : SphereS2) (u : Euc 2) :
    Injective (fderiv ℝ (chartAt Euc4 (annularSphereLocalCoreMap4D g n u) ∘
      annularSphereLocalCoreMap4D g n) u) := by
  let w : SphereS2 := ⟨sphereLocalParam4D n u,sphereLocalParam4D_mem_sphere n u⟩
  let v : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let J := annularSphereLocalFramedMap4D g n
  let F := annularSphereLocalCoreMap4D g n
  have hF : F=J ∘ euc4IncL_A6 := by
    funext z
    change g.extMap (sphereLocalParam4D n z,0) =
      g.extMap (sphereLocalParam4D n (euc4ToEuc2Prod (euc2ProdToEuc4 (z,0))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (z,0))).2)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hpt : F u = g.framing (w,v) := g.extMap_eq w v
  let e := chartAt Euc4 (F u)
  have hbij : Function.Bijective (fderiv ℝ (e ∘ J) (euc4IncL_A6 u)) := by
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (F u) ∘ J) (euc2ProdToEuc4 (u,0)))
    rw [hpt]
    exact annularSphereLocalFramedMap4D_bijective_fderiv_of_hemisphere g (rfl : sphereLocalParam4D n u=w.1) (hreg w v)
  have hE : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (J (euc4IncL_A6 u)) := by
    rw [←show F u=J (euc4IncL_A6 u) from congrFun hF u]
    exact (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=F u)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))
  have hJ : DifferentiableAt ℝ (e ∘ J) (euc4IncL_A6 u) :=
    (contMDiffAt_iff_contDiffAt.mp (hE.comp _ (contMDiff_annularSphereLocalFramedMap4D g n).contMDiffAt)).differentiableAt (by simp)
  change Injective (fderiv ℝ (e ∘ F) u)
  rw [hF]
  change Injective (fderiv ℝ ((e ∘ J) ∘ euc4IncL_A6) u)
  rw [(hJ.hasFDerivAt.comp u euc4IncL_A6.hasFDerivAt).fderiv]
  exact hbij.1.comp (fun a b he => by
    have h : (a,(0:Euc 2))=(b,0) := euc4ToEuc2ProdCLE_A6.symm.injective he
    exact congrArg Prod.fst h)

private def step3ArchProject : Euc4 →L[ℝ] Euc 2 :=
  ({toFun:=fun z => WithLp.toLp 2 ![z 0,z 2],
    map_add':=fun _ _ => by ext i;fin_cases i <;> rfl,
    map_smul':=fun _ _ => by ext i;fin_cases i <;> rfl} :
      Euc4 →ₗ[ℝ] Euc 2).toContinuousLinearMap

/-- One actual model crossing pair has opposite signs in the actual
oriented attaching-sphere coordinates. The omitted south pole need only
lie outside the thick collar, as can be arranged using its geometric dual. -/
theorem step3_liftedModelArchSigns_annular
    (orient : SmoothOrientation4D M)
    (E : Euc4→M)
    (hE : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E whitneyModelOuterThickOpen)
    (hbij : ∀ z∈whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hinj : Set.InjOn E whitneyModelOuterThickOpen)
    (g : AnnularCInfFramedSphere M ∅) (hg_inj : Injective g.core)
    (hg_reg : ∀ (w : SphereS2) (v : ClosedD2),Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (w,v)) ∘ annularSphereLocalFramedMap4D g w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (hExact : Set.range g.core ∩ E '' whitneyModelOuterThickOpen =
      E '' {z ∈ whitneyModelOuterThickOpen | z 1=2-2*(z 0)^2 ∧ z 3=0})
    (hSouth : g.core southPoleS2 ∉ E '' whitneyModelOuterThickOpen)
    {m : ℕ} (hm : 1≤m)
    (hR : thinSuperEllipsoidArchHitRadius m (1/4096) < 1+1/4096) :
    let pNeg : Euc 2 := WithLp.toLp 2 ![0,-thinSuperEllipsoidArchHitRadius m (1/4096)]
    let pPos : Euc 2 := WithLp.toLp 2 ![0,thinSuperEllipsoidArchHitRadius m (1/4096)]
    let wNeg := thinSuperEllipsoidArchNegPt m (1/4096) hm (by norm_num)
    let wPos := thinSuperEllipsoidArchPosPt m (1/4096) hm (by norm_num)
    let L := thinSuperEllipsoidSphere4D m (1/4096) hm (by norm_num) (by norm_num)
    ∃ qNeg qPos : SphereS2,
      g.core qNeg = E (archSheet4D pNeg) ∧
      g.core qPos = E (archSheet4D pPos) ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qNeg)
        (E ∘ sphereLocalCoreMap4D L wNeg) (sphereLocalCoord4D qNeg) (sphereLocalCoord4D wNeg) ≠ 0 ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qNeg)
        (E ∘ sphereLocalCoreMap4D L wNeg) (sphereLocalCoord4D qNeg) (sphereLocalCoord4D wNeg) =
      -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qPos)
        (E ∘ sphereLocalCoreMap4D L wPos) (sphereLocalCoord4D qPos) (sphereLocalCoord4D wPos) := by
  classical
  intro pNeg pPos wNeg wPos L
  letI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc 3) 1)
  let R := thinSuperEllipsoidArchHitRadius m (1/4096)
  have hRp : 0<R := mul_pos (by norm_num)
    (thinSuperEllipsoidArchXVal_pos hm (by norm_num : (0:ℝ)<1/4096))
  let J := Icc (-R) R
  let a : ℝ→Euc 2 := fun t => WithLp.toLp 2 ![(0:ℝ),t]
  have hac : Continuous a :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> first | exact continuous_const | exact continuous_id)
  have haT (t : J) : archSheet4D (a t.1) ∈ whitneyModelOuterThickOpen := by
    apply (show whitneyModelBigCollar⊆whitneyModelOuterThickOpen from by
      rw [←whitneyBigCollarTubeParam_image_Q3Closed_one]
      exact (Set.image_mono (Set.prod_mono Subset.rfl fun y hy =>
        lt_of_le_of_lt (show q3Gauge y≤1 from hy) (by norm_num))).trans
        whitneyBigCollarTubeParam_image_open_subset_outerThickOpen)
    apply thinBox_1_4096_subset_bigCollar
    have ht : |t.1|≤R := abs_le.mpr t.2
    simp only [a,archSheet4D,Set.mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three]
    refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
    change t.1^2+0^2<(1+1/4096)^2
    rw [zero_pow (by decide : 2≠0),add_zero,←sq_abs t.1]
    exact sq_lt_sq' (by linarith [abs_nonneg t.1]) (ht.trans_lt hR)
  have haG (t : J) : E (archSheet4D (a t.1)) ∈ Set.range g.core := by
    have he : E (archSheet4D (a t.1)) ∈ E ''
        {z ∈ whitneyModelOuterThickOpen | z 1=2-2*(z 0)^2 ∧ z 3=0} :=
      ⟨_,⟨haT t,rfl,rfl⟩,rfl⟩
    rw [←hExact] at he
    exact he.1
  let hg := (g.core.continuous.isClosedEmbedding hg_inj).isEmbedding
  let q : J→SphereS2 := fun t => hg.toHomeomorph.symm ⟨E (archSheet4D (a t.1)),haG t⟩
  have hq (t : J) : g.core (q t)=E (archSheet4D (a t.1)) := by
    exact congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ⟨_,haG t⟩)
  have hqcont : Continuous q := by
    apply hg.toHomeomorph.symm.continuous.comp
    exact Continuous.subtype_mk ((hE.continuousOn.comp_continuous
      (contDiff_archSheet4D.continuous.comp (hac.comp continuous_subtype_val)) haT)) _
  have hqSouth (t:J) : q t≠southPoleS2 := by
    intro he
    exact hSouth ⟨_,haT t,by rw [←hq t,he]⟩
  have hqden (t:J) : 1+(q t).1 2≠0 := by
    intro hzero
    have hn := congrArg (fun x:ℝ => x^2) (mem_sphere_zero_iff_norm.mp (q t).2)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at hn
    simp only [Real.norm_eq_abs,sq_abs] at hn
    have hx : (q t).1 0=0 := by nlinarith [sq_nonneg ((q t).1 1)]
    have hy : (q t).1 1=0 := by nlinarith [sq_nonneg ((q t).1 0)]
    apply hqSouth t
    apply Subtype.ext
    ext i;fin_cases i <;> simp [southPoleS2,hx,hy] <;> linarith
  let u : J→Euc 2 := fun t => sphereLocalInv4D northPoleS2 (q t).1
  have hucont : Continuous u := by
    have hci (i : Fin 3) : Continuous (fun t:J => (q t).1 i) :=
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp hqcont)
    have hd : Continuous (fun t:J => 1+(q t).1 2) := continuous_const.add (hci 2)
    have he : u=fun t => WithLp.toLp 2 ![(q t).1 0/(1+(q t).1 2),(q t).1 1/(1+(q t).1 2)] := by
      funext t; simp [u,sphereLocalInv4D,northPoleS2]
    rw [he]
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i;fin_cases i
    · exact (hci 0).div hd hqden
    · exact (hci 1).div hd hqden
  have hup (t:J) : sphereLocalParam4D northPoleS2 (u t)=(q t).1 :=
    sphereLocalParam4D_sphereLocalInv4D northPoleS2 (q t).2 (by simpa [northPoleS2] using hqden t)

  obtain ⟨e,he,htarget,hsource,hleft,hright⟩ :=
    exists_step3_maximalAtlas_of_regularChart isOpen_whitneyModelOuterThickOpen E hE hbij hinj
  let F := annularSphereLocalCoreMap4D g northPoleS2
  let A : Euc 2→M := E ∘ archSheet4D
  let U := F ⁻¹' e.source
  let T : Euc 2→Euc 2 := step3ArchProject ∘ e ∘ F
  have hFsm := contMDiff_annularSphereLocalCoreMap4D g northPoleS2
  have hU : IsOpen U := e.open_source.preimage hFsm.continuous
  have hTsm : ContDiffOn ℝ ∞ T U :=
    (step3ArchProject.contDiff.comp_contDiffOn ((contMDiffOn_of_mem_maximalAtlas he).comp
      hFsm.contMDiffOn (fun _ hx => hx)).contDiffOn)
  have hFmem (x:Euc 2) : F x∈Set.range g.core := by
    let w : SphereS2 := ⟨sphereLocalParam4D northPoleS2 x,sphereLocalParam4D_mem_sphere _ _⟩
    exact ⟨w,(g.extMap_eq w ⟨0,mem_closedBall_self zero_le_one⟩).symm⟩
  have hEq : ∀ x∈U,F x=A (T x) := by
    intro x hx
    obtain ⟨z,hz,heq⟩ : F x∈E '' {z ∈ whitneyModelOuterThickOpen | z 1=2-2*(z 0)^2 ∧ z 3=0} := by
      rw [←hExact]
      exact ⟨hFmem x,hsource ▸ hx⟩
    have hzE : e (F x)=z := by rw [←heq,hleft z hz.1]
    have hpr : archSheet4D (step3ArchProject z)=z := by
      ext i;fin_cases i
      · rfl
      · exact hz.2.1.symm
      · rfl
      · exact hz.2.2.symm
    change F x=E (archSheet4D (step3ArchProject (e (F x))))
    rw [hzE,hpr,heq]
  have hFu (t:J) : F (u t)=g.core (q t) := by
    change g.extMap (sphereLocalParam4D northPoleS2 (u t),0)=_
    rw [hup];exact g.extMap_eq (q t) ⟨0,mem_closedBall_self zero_le_one⟩
  have hTu (t:J) : T (u t)=a t.1 := by
    change step3ArchProject (e (F (u t)))=a t.1
    rw [hFu,hq,hleft _ (haT t)]
    ext i;fin_cases i <;> rfl
  have hUs (t:J) : u t∈U := by
    change F (u t)∈e.source
    rw [hFu,hq,hsource]; exact ⟨_,haT t,rfl⟩
  let S := Set.range u
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hS : IsPreconnected S := isPreconnected_range hucont
  have hSU : S⊆U := by rintro _ ⟨t,rfl⟩;exact hUs t
  have hAs (x:Euc 2) (hx:x∈S) : ContMDiffAt (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ A (T x) := by
    obtain ⟨t,rfl⟩ := hx
    rw [hTu]
    exact (hE.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds (haT t))).comp _ contDiff_archSheet4D.contMDiff.contMDiffAt
  let tNeg : J := ⟨-R,le_rfl,by linarith⟩
  let tPos : J := ⟨R,by linarith,le_rfl⟩
  have hmSign := step3_liftedModelArchSigns orient E hE hbij hinj hm hR
  change manifoldTransverseSign4D orient A (E ∘ sphereLocalCoreMap4D L wNeg) pNeg (sphereLocalCoord4D wNeg) ≠ 0 ∧ _ at hmSign
  have htNeg : T (u tNeg)=pNeg := hTu tNeg
  have htPos : T (u tPos)=pPos := hTu tPos
  obtain ⟨hSign0,hSign1⟩ := step3_oppositeSigns_sheetTransition orient hU hS hSU hTsm hAs
    (fun x _ => step3_annularCoreChart_injective_deriv g hg_reg northPoleS2 x) hEq
    (show u tNeg∈S from ⟨tNeg,rfl⟩) (show u tPos∈S from ⟨tPos,rfl⟩)
    (B₀:=E ∘ sphereLocalCoreMap4D L wNeg) (B₁:=E ∘ sphereLocalCoreMap4D L wPos)
    (y₀:=sphereLocalCoord4D wNeg) (y₁:=sphereLocalCoord4D wPos)
    (htNeg.symm ▸ hmSign.1) (by rw [htNeg,htPos];exact hmSign.2)
  have hcrossNeg : F (u tNeg)=(E ∘ sphereLocalCoreMap4D L wNeg) (sphereLocalCoord4D wNeg) := by
    rw [hFu,hq,Function.comp_apply,sphereLocalCoreMap4D_apply_coord]
    exact congrArg E (thinSuperEllipsoidArchNegPt_core_eq hm (by norm_num) (by norm_num)).symm
  have hcrossPos : F (u tPos)=(E ∘ sphereLocalCoreMap4D L wPos) (sphereLocalCoord4D wPos) := by
    rw [hFu,hq,Function.comp_apply,sphereLocalCoreMap4D_apply_coord]
    exact congrArg E (thinSuperEllipsoidArchPosPt_core_eq hm (by norm_num) (by norm_num)).symm
  have hs (t:J) (B : Euc 2→M) (y:Euc 2) (hEqB : F (u t)=B y) :
      manifoldTransverseSign4D orient F B (u t) y =
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g (q t)) B
        (sphereLocalCoord4D (q t)) y := by
    rw [←manifoldTransverseSign4D_swap_s3b orient hEqB]
    rw [manifoldTransverseSign4D_annular_invariant_right orient g (hup t)]
    exact manifoldTransverseSign4D_swap_s3b orient (by
      rw [annularSphereLocalCoreMap4D_apply_coord,←hFu];exact hEqB)
  rw [hs tNeg _ _ hcrossNeg] at hSign0 hSign1
  rw [hs tPos _ _ hcrossPos] at hSign1
  exact ⟨q tNeg,q tPos,hq tNeg,hq tPos,hSign0,hSign1⟩

end
#print axioms step3_annularCoreChart_injective_deriv
#print axioms step3_liftedModelArchSigns_annular
end Poincare4DModern.Outer
