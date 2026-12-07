import Poincare4DModern.Core.OAIRootBaseMeridianTransport4D
import Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D
import Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D
import Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

/-! Guiding coordinates in the punctured root base through two actual
points. Reuse the existing geometric arc avoiding round disks and
finite bad points, then affinely fit a closed unit disk in its strip. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

private lemma guideDiscRound (c : Euc2) {r : ℝ} (hr : 0 < r) :
    (EmbeddedDisc2D.ofRoundBall c hr).disc = closedBall c r := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    change c+r • u ∈ closedBall c r
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hu)
  · intro hx
    have hx' : ‖x-c‖ ≤ r := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
    refine ⟨r⁻¹ • (x-c),?_,?_⟩
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_eq_div,div_le_one hr]
      exact hx'
    · change c+r • (r⁻¹ • (x-c))=x
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]

/-- A global smooth planar reparametrization whose entire closed unit
disk lies in the strict punctured base and avoids the chosen finite set.
The two designated guide points are strictly interior. -/
theorem exists_rootBaseGuideDiffeo {g : ℕ} (hg : 1 ≤ g) {p q : Euc2}
    (hp : p ∈ strictRootPuncturedBase g) (hq : q ∈ strictRootPuncturedBase g)
    (hpq : p ≠ q) {Z : Set Euc2} (hZ : Z.Finite) (hpZ : p ∉ Z) (hqZ : q ∉ Z) :
    ∃ (ψ : SmoothEucDiffeo 2) (a b : Euc2),
      a ∈ OpenD2 ∧ b ∈ OpenD2 ∧ a ≠ b ∧ ψ.toEquiv a = p ∧ ψ.toEquiv b = q ∧
      (∀ u : Euc2, ‖u‖ ≤ 1 → ψ.toEquiv u ∈ strictRootPuncturedBase g ∧ ψ.toEquiv u ∉ Z) := by
  let D : Fin g → EmbeddedDisc2D := fun j => EmbeddedDisc2D.ofRoundBall
    (punctureCenter g j) (punctureRadius_pos hg)
  have hdEq (j : Fin g) : (D j).disc = closedBall (punctureCenter g j) (punctureRadius g) :=
    guideDiscRound _ (punctureRadius_pos hg)
  let Z' := Z ∩ strictRootPuncturedBase g
  have hZ' : Z'.Finite := hZ.subset inter_subset_left
  have hDsub (j : Fin g) : (D j).disc ⊆ OpenD2 := by
    intro x hx
    rw [hdEq,Metric.mem_closedBall,dist_eq_norm] at hx
    exact mem_ball_zero_iff.mpr (lt_trans (punctureBall_norm_lt_quarter hg j hx) (by norm_num))
  have hDpw : Pairwise (fun i j => Disjoint (D i).disc (D j).disc) := by
    intro i j hij
    rw [hdEq,hdEq,Set.disjoint_left]
    intro x hxi hxj
    rw [Metric.mem_closedBall,dist_eq_norm] at hxi hxj
    have htri := norm_add_le (punctureCenter g i-x) (x-punctureCenter g j)
    rw [show punctureCenter g i-x+(x-punctureCenter g j)=punctureCenter g i-punctureCenter g j by abel,
      norm_sub_rev (punctureCenter g i) x] at htri
    linarith [punctureCenter_sep hg hij,punctureRadius_pos hg]
  have hDab (j : Fin g) : p ∉ (D j).disc ∧ q ∉ (D j).disc := by
    simp only [hdEq,Metric.mem_closedBall,dist_eq_norm]
    exact ⟨not_le_of_gt (hp.2 j),not_le_of_gt (hq.2 j)⟩
  have hDZ (j : Fin g) : Disjoint (D j).disc Z' := by
    rw [Set.disjoint_left,hdEq]
    intro x hx hx'
    exact (not_le_of_gt (hx'.2.2 j)) (by simpa [Metric.mem_closedBall,dist_eq_norm] using hx)
  obtain ⟨Ψ,y,δ,hδ,hΨ,hΨinv,_,hea,heb,hstrip⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 p q hpq
      (mem_ball_zero_iff.mpr hp.1) (mem_ball_zero_iff.mpr hq.1)
      hZ' (fun h => hpZ h.1) (fun h => hqZ h.1) D hDsub hDpw hDab hDZ
  let s : ℝ := 1/4+δ/2
  let t : ℝ := δ/2
  have hs : 0 < s := by dsimp [s]; linarith
  have ht : 0 < t := half_pos hδ
  let L : SmoothEucDiffeo 2 :=
    { toEquiv :=
        { toFun := fun u => WithLp.toLp 2 ![s * u 0,y+t*u 1]
          invFun := fun u => WithLp.toLp 2 ![u 0 / s,(u 1-y)/t]
          left_inv := by
            intro u; ext i; fin_cases i
            · change (s*u 0)/s=u 0; exact mul_div_cancel_left₀ _ hs.ne'
            · change (y+t*u 1-y)/t=u 1
              rw [show y+t*u 1-y=t*u 1 by ring,mul_div_cancel_left₀ _ ht.ne']
          right_inv := by
            intro u; ext i; fin_cases i
            · change s*(u 0/s)=u 0; exact mul_div_cancel₀ _ hs.ne'
            · change y+t*((u 1-y)/t)=u 1
              rw [mul_div_cancel₀ _ ht.ne']; ring }
      contDiff_toFun := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff
        · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).contDiff)
      contDiff_invFun := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff.div_const s
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).contDiff.sub contDiff_const).div_const t }
  let P : SmoothEucDiffeo 2 := ⟨Ψ.toEquiv,hΨ,hΨinv⟩
  let ψ := L.trans P
  let a : Euc2 := (-(1/4:ℝ)/s) • torusBaseE0
  let b : Euc2 := ((1/4:ℝ)/s) • torusBaseE0
  have ha : a ∈ OpenD2 := by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg hs.le,norm_torusBaseE0,mul_one]
    norm_num
    exact (div_lt_one hs).mpr (by dsimp [s]; linarith)
  have hb : b ∈ OpenD2 := by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg hs.le,norm_torusBaseE0,mul_one]
    norm_num
    exact (div_lt_one hs).mpr (by dsimp [s]; linarith)
  have haL : L.toEquiv a = WithLp.toLp 2 ![-(1/4:ℝ),y] := by
    ext i; fin_cases i
    · change s*((-(1/4:ℝ)/s)*torusBaseE0 0)=-(1/4:ℝ)
      simp [torusBaseE0,mul_div_cancel₀ _ hs.ne']
    · change y+t*((-(1/4:ℝ)/s)*torusBaseE0 1)=y
      simp [torusBaseE0]
  have hbL : L.toEquiv b = WithLp.toLp 2 ![(1/4:ℝ),y] := by
    ext i; fin_cases i
    · change s*(((1/4:ℝ)/s)*torusBaseE0 0)=(1/4:ℝ)
      simp [torusBaseE0,mul_div_cancel₀ _ hs.ne']
    · change y+t*(((1/4:ℝ)/s)*torusBaseE0 1)=y
      simp [torusBaseE0]
  have hap : ψ.toEquiv a=p := by change Ψ (L.toEquiv a)=p; rw [haL,hea]
  have hbq : ψ.toEquiv b=q := by change Ψ (L.toEquiv b)=q; rw [hbL,heb]
  refine ⟨ψ,a,b,ha,hb,fun hab => hpq (hap.symm.trans ((congrArg ψ.toEquiv hab).trans hbq)),hap,hbq,fun u hu => ?_⟩
  have hcoord (i : Fin 2) : |u i| ≤ 1 :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i : |u i| ≤ ‖u‖).trans hu
  have hx : |L.toEquiv u 0| ≤ 1/4+δ := by
    change |s*u 0| ≤ 1/4+δ
    rw [abs_mul,abs_of_pos hs]
    exact (mul_le_of_le_one_right hs.le (hcoord 0)).trans (by dsimp [s]; linarith)
  have hy : |L.toEquiv u 1-y| ≤ δ := by
    change |y+t*u 1-y| ≤ δ
    rw [show y+t*u 1-y=t*u 1 by ring,abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le (hcoord 1)).trans (by dsimp [t]; linarith)
  obtain ⟨hopen,havoid,hhole⟩ := hstrip (L.toEquiv u) hx hy
  have hstrict : ψ.toEquiv u ∈ strictRootPuncturedBase g := by
    change Ψ (L.toEquiv u) ∈ strictRootPuncturedBase g
    refine ⟨mem_ball_zero_iff.mp hopen,fun j => ?_⟩
    have h := hhole j
    rw [hdEq,Metric.mem_closedBall,dist_eq_norm] at h
    exact lt_of_not_ge h
  exact ⟨hstrict,fun hz => havoid ⟨hz,hstrict⟩⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_rootBaseGuideDiffeo

namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- Lift a planar smooth reparametrization, keeping a normal radius
of precisely 1/2. Its full four-dimensional derivative is bijective. -/
private def guideBaseLift (ψ : SmoothEucDiffeo 2) : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1,
        (1/2:ℝ) • (euc4ToEuc2Prod z).2)
      invFun := fun z => euc2ProdToEuc4 (ψ.toEquiv.symm (euc4ToEuc2Prod z).1,
        (2:ℝ) • (euc4ToEuc2Prod z).2)
      left_inv := by
        intro z
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4,Equiv.symm_apply_apply,smul_smul]
        rw [show (2:ℝ)*(1/2)=1 by norm_num,one_smul,euc2ProdToEuc4_euc4ToEuc2Prod]
      right_inv := by
        intro z
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4,Equiv.apply_symm_apply,smul_smul]
        rw [show (1/2:ℝ)*2=1 by norm_num,one_smul,euc2ProdToEuc4_euc4ToEuc2Prod] }
  contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp
    ((ψ.contDiff_toFun.comp euc4FstCLM.contDiff).prodMk (euc4SndCLM.contDiff.const_smul (1/2:ℝ)))
  contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp
    ((ψ.contDiff_invFun.comp euc4FstCLM.contDiff).prodMk (euc4SndCLM.contDiff.const_smul (2:ℝ)))

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- From a smooth model-coordinate guide disk entirely in the strict
root base, obtain a genuine framed four-dimensional guide handle. The
global extension agrees as a germ with the original smooth local map,
so retains the full-rank derivatives, including on the closed boundary.
The guide is embedded, lies in the actual root's interior, and avoids
all upper-stage thickenings. -/
theorem SmoothModelHeight2Grope4D.exists_framedGuideDisc_of_diffeo
    (G : SmoothModelHeight2Grope4D b) (ψ : SmoothEucDiffeo 2)
    (hψ : ∀ u : Euc2, ‖u‖ ≤ 1 → ψ.toEquiv u ∈ strictRootPuncturedBase G.stage1.toThickened.genus) :
    ∃ (bF : FramedDiskBoundary M K) (F : CInfFramedDisc bF),
      (∀ x : StandardHandle, F.extMap (handleToEuc4 x) =
        G.stage1.baseMap (euc2ProdToEuc4 (ψ.toEquiv x.1.1,(1/2:ℝ) • x.2.1))) ∧
      Function.Injective F.framing ∧
      (∀ x : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 x)) ∘ F.extMap) (handleToEuc4 x))) ∧
      range F.framing ⊆ G.stage1.toThickened.intSet ∧
      (∀ j, Disjoint (range F.framing) (G.stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range F.framing) (G.stage2B j).toThickened.thickening) := by
  let S := G.stage1
  let L := guideBaseLift ψ
  let F₀ := S.baseMap ∘ L.toEquiv
  let W := L.toEquiv ⁻¹' S.baseOpenDom
  have hWo : IsOpen W := S.isOpen_baseOpenDom.preimage L.contDiff_toFun.continuous
  have hNorm (x : StandardHandle) : ‖(1/2:ℝ) • x.2.1‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_of_le_one_right (by norm_num) (norm_le_one_of_closedD2 x.2)
  let basePoint (x : StandardHandle) : Euc2 := ψ.toEquiv x.1.1
  have hbase (x : StandardHandle) : basePoint x ∈ strictRootPuncturedBase S.toThickened.genus :=
    hψ _ (norm_le_one_of_closedD2 x.1)
  let normal (x : StandardHandle) : ClosedD2 :=
    ⟨(1/2:ℝ) • x.2.1,mem_closedBall_zero_iff.mpr ((hNorm x).trans (by norm_num))⟩
  let P (x : StandardHandle) : StandardHandle :=
    (⟨basePoint x,mem_closedBall_zero_iff.mpr (hbase x).1.le⟩,normal x)
  have hP (x : StandardHandle) : P x ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
    fun j => ((hbase x).2 j).le
  have hLift (x : StandardHandle) : L.toEquiv (handleToEuc4 x) = handleToEuc4 (P x) := by
    change euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod (handleToEuc4 x)).1,
      (1/2:ℝ) • (euc4ToEuc2Prod (handleToEuc4 x)).2) = handleToEuc4 (P x)
    rw [euc4ToEuc2Prod_handleToEuc4]
    rfl
  have hmem (x : StandardHandle) : L.toEquiv (handleToEuc4 x) ∈
      handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos :=
    ⟨P x,hP x,(hLift x).symm⟩
  have hWsub : handleToEuc4 '' (univ : Set StandardHandle) ⊆ W := by
    rintro _ ⟨x,_,rfl⟩
    exact S.base_subset_dom (hmem x)
  have hF₀ : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F₀ W :=
    S.contMDiffOn_baseMap.comp L.contDiff_toFun.contMDiff.contMDiffOn (fun _ hx => hx)
  have hF₀bij (z : Euc4) (hz : z ∈ W) : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F₀ z) ∘ F₀) z) := by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (L.toEquiv z)) ∘ S.baseMap) (L.toEquiv z) := by
      have hcd := S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hz)
      have hch := (contMDiffAt_iff.mp hcd).2
      simpa [modelWithCornersSelf_coe,Function.comp_def] using
        (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    have h2 : DifferentiableAt ℝ L.toEquiv z := (L.contDiff_toFun.differentiable (by simp)) z
    have hcomp : fderiv ℝ (chartAt Euc4 (F₀ z) ∘ F₀) z =
        fderiv ℝ (chartAt Euc4 (S.baseMap (L.toEquiv z)) ∘ S.baseMap) (L.toEquiv z) ∘L
          fderiv ℝ L.toEquiv z := fderiv_comp z h1 h2
    rw [hcomp]
    exact (S.bij_fderiv_baseMap _ hz).comp (L.bijective_fderiv z)
  obtain ⟨E,hEd,hEv,hEq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hWo hWsub hF₀
  have hEbij (x : StandardHandle) : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 x)) ∘ E) (handleToEuc4 x)) := by
    have hev : (chartAt Euc4 (E (handleToEuc4 x)) ∘ E) =ᶠ[𝓝 (handleToEuc4 x)]
        (chartAt Euc4 (F₀ (handleToEuc4 x)) ∘ F₀) := by
      rw [hEq x]
      exact (hEv _ ⟨x,trivial,rfl⟩).mono fun _ hu => congrArg _ hu
    rw [hev.fderiv_eq]
    exact hF₀bij _ (hWsub ⟨x,trivial,rfl⟩)
  let Φ : C(StandardHandle,M) := ⟨E ∘ handleToEuc4,hEd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  have hΦeq (x : StandardHandle) : Φ x = S.baseMap (handleToEuc4 (P x)) := by
    change E (handleToEuc4 x) = _
    rw [hEq x]
    change S.baseMap (L.toEquiv (handleToEuc4 x)) = _
    rw [hLift x]
  have hΦinj : Injective Φ := by
    intro x y hxy
    rw [hΦeq x,hΦeq y] at hxy
    have he := S.injOn_base ⟨P x,hP x,rfl⟩ ⟨P y,hP y,rfl⟩ hxy
    rw [←hLift x,←hLift y] at he
    exact isEmbedding_handleToEuc4.injective (L.toEquiv.injective he)
  have hΦint : range Φ ⊆ S.toThickened.intSet := by
    rintro _ ⟨x,rfl⟩
    rw [hΦeq x,S.intSet_eq]
    refine Or.inl (Or.inl ⟨_,⟨P x,⟨?_,(hbase x).2⟩,rfl⟩,rfl⟩)
    exact ⟨mem_ball_zero_iff.mpr (hbase x).1,
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (hNorm x) (by norm_num))⟩
  have hΦK : Disjoint (range Φ) K := S.toThickened.disjoint_K.mono_left
    (hΦint.trans S.toThickened.intSet_subset)
  have hGeo (x : StandardHandle) := G.strictBase_core_and_higher (hbase x) (normal x)
  have hΦA (j : Fin S.toThickened.genus) : Disjoint (range Φ) (G.stage2A j).toThickened.thickening := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ hx
    rw [hΦeq x] at hx
    exact (hGeo x).2.2.1 j hx
  have hΦB (j : Fin S.toThickened.genus) : Disjoint (range Φ) (G.stage2B j).toThickened.thickening := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ hx
    rw [hΦeq x] at hx
    exact (hGeo x).2.2.2 j hx
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  let bF : FramedDiskBoundary M K :=
    ⟨Φ ∘ Subtype.val,(Φ.continuous.isClosedEmbedding hΦinj).isEmbedding.comp IsEmbedding.subtypeVal,
      hΦK.mono_left (by rintro _ ⟨x,rfl⟩; exact ⟨x.1,rfl⟩)⟩
  let F : CInfFramedDisc bF :=
    { framing := Φ
      agrees_boundary := fun _ => rfl
      disjoint_K := hΦK
      locally_injective := fun _ => ⟨univ,univ_mem,hΦinj.injOn⟩
      extMap := E
      contMDiff_extMap := hEd
      extMap_eq := fun _ => rfl }
  refine ⟨bF,F,fun x => ?_,hΦinj,hEbij,hΦint,hΦA,hΦB⟩
  change Φ x = _
  exact hΦeq x

/-- A genuine globally smooth guide handle through any two distinct
clear base points, avoiding the given finite bad base set throughout
its core. This is the concrete source `F` for a root-level tube along
a guiding arc. Avoidance of an arbitrary external compact obstacle
(e.g. a protected inward collar) is not asserted. -/
theorem SmoothModelHeight2Grope4D.exists_rootBaseGuideDisc
    (G : SmoothModelHeight2Grope4D b) {p q : Euc2}
    (hp : p ∈ strictRootPuncturedBase G.stage1.toThickened.genus)
    (hq : q ∈ strictRootPuncturedBase G.stage1.toThickened.genus)
    (hpq : p ≠ q) {Z : Set Euc2} (hZ : Z.Finite) (hpZ : p ∉ Z) (hqZ : q ∉ Z) :
    ∃ (bF : FramedDiskBoundary M K) (F : CInfFramedDisc bF) (ψ : SmoothEucDiffeo 2) (x₀ x₁ : Euc2),
      x₀ ∈ OpenD2 ∧ x₁ ∈ OpenD2 ∧ x₀ ≠ x₁ ∧
      ψ.toEquiv x₀ = p ∧ ψ.toEquiv x₁ = q ∧
      (∀ u : Euc2, ‖u‖ ≤ 1 → ψ.toEquiv u ∈ strictRootPuncturedBase G.stage1.toThickened.genus ∧ ψ.toEquiv u ∉ Z) ∧
      (∀ x : StandardHandle, F.extMap (handleToEuc4 x) =
        G.stage1.baseMap (euc2ProdToEuc4 (ψ.toEquiv x.1.1,(1/2:ℝ) • x.2.1))) ∧
      discCoreMap4D F x₀ = G.stage1.baseMap (euc2ProdToEuc4 (p,0)) ∧
      discCoreMap4D F x₁ = G.stage1.baseMap (euc2ProdToEuc4 (q,0)) ∧
      Function.Injective F.framing ∧
      (∀ x : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 x)) ∘ F.extMap) (handleToEuc4 x))) ∧
      range F.framing ⊆ G.stage1.toThickened.intSet ∧
      (∀ j, Disjoint (range F.framing) (G.stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range F.framing) (G.stage2B j).toThickened.thickening) := by
  obtain ⟨ψ,x₀,x₁,hx₀,hx₁,hxx,h0,h1,hψ⟩ :=
    exists_rootBaseGuideDiffeo G.stage1.genus_pos hp hq hpq hZ hpZ hqZ
  obtain ⟨bF,F,hF,hFi,hFbij,hFsub,hFA,hFB⟩ := G.exists_framedGuideDisc_of_diffeo ψ
    (fun u hu => (hψ u hu).1)
  refine ⟨bF,F,ψ,x₀,x₁,hx₀,hx₁,hxx,h0,h1,hψ,hF,?_,?_,hFi,hFbij,hFsub,hFA,hFB⟩
  · let P : StandardHandle := (⟨x₀,ball_subset_closedBall hx₀⟩,⟨0,mem_closedBall_self zero_le_one⟩)
    change F.extMap (handleToEuc4 P) = _
    rw [hF P]
    change G.stage1.baseMap (euc2ProdToEuc4 (ψ.toEquiv x₀,(1/2:ℝ) • (0:Euc2))) = _
    rw [h0,smul_zero]
  · let P : StandardHandle := (⟨x₁,ball_subset_closedBall hx₁⟩,⟨0,mem_closedBall_self zero_le_one⟩)
    change F.extMap (handleToEuc4 P) = _
    rw [hF P]
    change G.stage1.baseMap (euc2ProdToEuc4 (ψ.toEquiv x₁,(1/2:ℝ) • (0:Euc2))) = _
    rw [h1,smul_zero]

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelHeight2Grope4D.exists_framedGuideDisc_of_diffeo
#print axioms Poincare4DModern.Core.SmoothModelHeight2Grope4D.exists_rootBaseGuideDisc

namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K Kf : Set M}
  {b : FramedDiskBoundary M K} {bF : FramedDiskBoundary M Kf}

private lemma guideDisc_sign_congr (orient : SmoothOrientation4D M)
    {α₁ α₂ β : Euc2 → M} {x y : Euc2} (hα : α₁ =ᶠ[𝓝 x] α₂) :
    manifoldTransverseSign4D orient α₁ β x y = manifoldTransverseSign4D orient α₂ β x y := by
  unfold manifoldTransverseSign4D
  have hx : α₁ x = α₂ x := hα.eq_of_nhds
  rw [hx]
  unfold transverseSign
  have hfd : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x :=
    (hα.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  simp only [transverseDiffMap,hfd]
  rfl

/-- Exact root-core germ of the guide in its open core disk. This uses
only the values of its closed framed handle, because the source point
is strictly interior. -/
theorem SmoothModelSurfaceStage4D.guideDisc_core_germ
    (S : SmoothModelSurfaceStage4D b) (ψ : SmoothEucDiffeo 2)
    (F : CInfFramedDisc bF)
    (hF : ∀ w : StandardHandle, F.extMap (handleToEuc4 w) =
      S.baseMap (euc2ProdToEuc4 (ψ.toEquiv w.1.1,(1/2:ℝ) • w.2.1)))
    {x : Euc2} (hx : x ∈ OpenD2) :
    discCoreMap4D F =ᶠ[𝓝 x] (fun u => S.baseMap (euc2ProdToEuc4 (ψ.toEquiv u,0))) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with u hu
  let P : StandardHandle := (⟨u,ball_subset_closedBall hu⟩,⟨0,mem_closedBall_self zero_le_one⟩)
  change F.extMap (handleToEuc4 P) = S.baseMap (euc2ProdToEuc4 (ψ.toEquiv u,0))
  rw [hF P]
  change S.baseMap (euc2ProdToEuc4 (ψ.toEquiv u,(1/2:ℝ) • (0:Euc2))) = _
  rw [smul_zero]

/-- A guide reparametrizes the root transverse sign exactly by the
orientation of the nonsingular planar derivative. In particular a
transverse root--dual hit remains transverse as a guide--dual hit. -/
theorem SmoothModelSurfaceStage4D.guideDisc_sign_change_left
    (S : SmoothModelSurfaceStage4D b) (ψ : SmoothEucDiffeo 2)
    (F : CInfFramedDisc bF)
    (hF : ∀ w : StandardHandle, F.extMap (handleToEuc4 w) =
      S.baseMap (euc2ProdToEuc4 (ψ.toEquiv w.1.1,(1/2:ℝ) • w.2.1)))
    (orient : SmoothOrientation4D M) (β : Euc2 → M)
    {x y : Euc2} (hx : x ∈ OpenD2)
    (hxclear : ψ.toEquiv x ∈ strictRootPuncturedBase S.toThickened.genus) :
    manifoldTransverseSign4D orient (discCoreMap4D F) β x y =
      (if 0 < LinearMap.det (fderiv ℝ ψ.toEquiv x).toLinearMap then (1 : ℤ) else -1) *
      manifoldTransverseSign4D orient (fun u => S.baseMap (euc2ProdToEuc4 (u,0))) β (ψ.toEquiv x) y := by
  let A : Euc2 → Euc4 := fun u => euc2ProdToEuc4 (u,0)
  let α : Euc2 → M := S.baseMap ∘ A
  let P : StandardHandle := (⟨ψ.toEquiv x,mem_closedBall_zero_iff.mpr hxclear.1.le⟩,
    ⟨0,mem_closedBall_self zero_le_one⟩)
  have hP : P ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j => (hxclear.2 j).le
  have hDom : A (ψ.toEquiv x) ∈ S.baseOpenDom := S.base_subset_dom ⟨P,hP,rfl⟩
  have hA : ContDiff ℝ ∞ A := contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
  have hα : ContMDiffAt (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ α (ψ.toEquiv x) :=
    (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hDom)).comp _
      hA.contMDiff.contMDiffAt
  have hαdiff : DifferentiableAt ℝ (chartAt Euc4 (α (ψ.toEquiv x)) ∘ α) (ψ.toEquiv x) := by
    have h := (contMDiffAt_iff.mp hα).2
    simpa [modelWithCornersSelf_coe,Function.comp_def] using
      (h.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
  have hevg : discCoreMap4D F =ᶠ[𝓝 x] (α ∘ ψ.toEquiv) := S.guideDisc_core_germ ψ F hF hx
  rw [guideDisc_sign_congr orient hevg]
  exact manifoldTransverseSign4D_comp_diffeo_left orient hαdiff
    ((ψ.contDiff_toFun.differentiable (by simp)) x) (det_ne_zero_of_bijective_euc2 (ψ.bijective_fderiv x))

/-- The same change-of-sign formula for a moving surface hitting the
root: the root is now the right-hand surface of the signed crossing.
The actual equality of the intersection points is explicit. -/
theorem SmoothModelSurfaceStage4D.guideDisc_sign_change_right
    (S : SmoothModelSurfaceStage4D b) (ψ : SmoothEucDiffeo 2)
    (F : CInfFramedDisc bF)
    (hF : ∀ w : StandardHandle, F.extMap (handleToEuc4 w) =
      S.baseMap (euc2ProdToEuc4 (ψ.toEquiv w.1.1,(1/2:ℝ) • w.2.1)))
    (orient : SmoothOrientation4D M) (β : Euc2 → M)
    {x y : Euc2} (hx : x ∈ OpenD2)
    (hxclear : ψ.toEquiv x ∈ strictRootPuncturedBase S.toThickened.genus)
    (hEq : S.baseMap (euc2ProdToEuc4 (ψ.toEquiv x,0)) = β y) :
    manifoldTransverseSign4D orient β (discCoreMap4D F) y x =
      (if 0 < LinearMap.det (fderiv ℝ ψ.toEquiv x).toLinearMap then (1 : ℤ) else -1) *
      manifoldTransverseSign4D orient β (fun u => S.baseMap (euc2ProdToEuc4 (u,0))) y (ψ.toEquiv x) := by
  have he : discCoreMap4D F x = β y :=
    (S.guideDisc_core_germ ψ F hF hx).eq_of_nhds.trans hEq
  rw [manifoldTransverseSign4D_swap orient he,S.guideDisc_sign_change_left ψ F hF orient β hx hxclear]
  rw [manifoldTransverseSign4D_swap orient (α := fun u => S.baseMap (euc2ProdToEuc4 (u,0))) hEq]

/-- The actual V3 root dual therefore still has nonzero oriented
intersection with any guide through its distinguished root point. -/
theorem P1BGeometricHandoffV3.guideDisc_hit_sign
    [SecondCountableTopology M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    (ψ : SmoothEucDiffeo 2) (F : CInfFramedDisc bF)
    (hF : ∀ w : StandardHandle, F.extMap (handleToEuc4 w) =
      (G_W k).stage1.baseMap (euc2ProdToEuc4 (ψ.toEquiv w.1.1,(1/2:ℝ) • w.2.1)))
    {x : Euc2} (hx : x ∈ OpenD2) (hHit : ψ.toEquiv x = Q.hitBase k) :
    manifoldTransverseSign4D P.orient (discCoreMap4D F)
      (sphereLocalCoreMap4D (Q.dual k) (Q.hitSphere k)) x (sphereLocalCoord4D (Q.hitSphere k)) ≠ 0 := by
  have hc : ψ.toEquiv x ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus := by
    rw [hHit]
    refine ⟨?_,fun j => ?_⟩
    · linarith [Q.hit_room k,Q.patchRadius_pos k]
    · linarith [Q.hit_avoids_punctures k j,Q.patchRadius_pos k]
  rw [(G_W k).stage1.guideDisc_sign_change_left ψ F hF P.orient _ hx hc,hHit]
  have hne : manifoldTransverseSign4D P.orient
      (fun u : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (u,0)))
      (sphereLocalCoreMap4D (Q.dual k) (Q.hitSphere k)) (Q.hitBase k) (sphereLocalCoord4D (Q.hitSphere k)) ≠ 0 := by
    intro hz
    have hs := Q.hit_sign k
    rw [hz,abs_zero] at hs
    norm_num at hs
  exact mul_ne_zero (by split_ifs <;> norm_num) hne

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.guideDisc_core_germ
#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.guideDisc_sign_change_left
#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.guideDisc_sign_change_right
#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.guideDisc_hit_sign
