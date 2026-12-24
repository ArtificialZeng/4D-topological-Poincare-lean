import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PieceV3Handoff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Pairwise disjoint retained bases, by choosing the actual thinning
threshold after compact separation of the protected inner collars and
retained cores. No assumption of full-width clearance on the original
arbitrary transition band. This does not construct the tube tori. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

theorem preparedThinMap_product_eq_v3 (ρ a : ℝ) (x v : Euc2) :
    preparedThinMap ρ a (euc2ProdToEuc4 (x,v)) =
      euc2ProdToEuc4 (x,thinNormalScale ρ (2*a) (2*‖x‖) • v) := by
  simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv,
    thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    smul_smul, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul]

/-- The exact prescribed closed inner collar covers the entire original
full-width band of the Whitney handle with base radius at least 1/2. -/
theorem P1APreparedStage3Output_piece.protected_band_subset_collar
    (Q : P1APreparedStage3Output_piece η_fill P) (k : Q.S.κ) :
    (Q.S.whitney k).framing '' {p : StandardHandle | (1/2:ℝ)≤‖(p.1:Euc2)‖}
      ⊆ range (Q.S.outerCollar k).collarMap := by
  rintro _ ⟨p,hp,rfl⟩
  have hp1 : ‖(p.1:Euc2)‖≤1 := mem_closedBall_zero_iff.mp p.1.2
  let u : Euc2 := (1/2:ℝ) • p.1.1
  have hu : ‖u‖=(1/2:ℝ)*‖(p.1:Euc2)‖ := by
    dsimp only [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  have hu1 : ‖u‖≤1 := by rw [hu]; linarith
  have huLo : (1/4:ℝ)≤‖u‖ := by
    rw [hu]
    have h : (1/2:ℝ)≤‖(p.1:Euc2)‖ := hp
    linarith
  let q : outerCollarAnnulus := ⟨(⟨u,mem_closedBall_zero_iff.mpr hu1⟩,p.2),huLo⟩
  have hq : ‖(q.1.1:Euc2)‖≤1/2 := by change ‖u‖≤_; rw [hu]; linarith
  have hEq : preparedInnerHandle q hq=p := by
    apply Prod.ext
    · apply Subtype.ext
      change (2:ℝ) • ((1/2:ℝ) • p.1.1)=p.1.1
      rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
    · rfl
  refine ⟨q,?_⟩
  rw [Q.inner_match k q hq,hEq]

/-- A compact parameter domain and an open set containing its closed
outer-half band give an actual threshold strictly between any
prespecified a<1/2 and 1/2. -/
private theorem exists_parameter_band_inside_open
    {U : Set StandardHandle} (hU : IsOpen U)
    (hband : {p : StandardHandle | (1/2:ℝ)≤‖(p.1:Euc2)‖} ⊆ U)
    {a : ℝ} (ha : a<1/2) :
    ∃ a' : ℝ, a<a' ∧ a'<1/2 ∧ {p : StandardHandle | a'≤‖(p.1:Euc2)‖} ⊆ U := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  letI : CompactSpace StandardHandle := inferInstance
  by_cases hne : (Uᶜ).Nonempty
  · have hC : IsCompact Uᶜ := hU.isClosed_compl.isCompact
    have hcont : Continuous (fun p : StandardHandle => ‖(p.1:Euc2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    obtain ⟨p,hp,hMax⟩ := hC.exists_isMaxOn hne hcont.continuousOn
    have hpLt : ‖(p.1:Euc2)‖<1/2 :=
      lt_of_not_ge fun h => hp (hband h)
    let a' := max ((a+1/2)/2) ((‖(p.1:Euc2)‖+1/2)/2)
    refine ⟨a',(by linarith : a<(a+1/2)/2).trans_le (le_max_left _ _),
      max_lt (by linarith) (by linarith),?_⟩
    intro q hq
    by_contra hq'
    have hbound : ‖(q.1:Euc2)‖ ≤ ‖(p.1:Euc2)‖ := hMax hq'
    have hsmall : ‖(p.1:Euc2)‖ < a' :=
      (by linarith : ‖(p.1:Euc2)‖<(‖(p.1:Euc2)‖+1/2)/2).trans_le (le_max_right _ _)
    exact (not_le_of_gt hsmall) (hq.trans hbound)
  · refine ⟨(a+1/2)/2,by linarith,by linarith,?_⟩
    intro p _
    by_contra h
    exact hne ⟨p,h⟩

/-- Each separated compact base skeleton consists only of the retained
zero section and the literal prescribed closed outer-half band. Those
skeletons are pairwise disjoint and locally finite directly from Q.
A free threshold a' between Q.bandStart and 1/2, followed by a sufficiently
small positive normal width, keeps the entire retained punctured base in
the interior of its selected disjoint compact neighborhood. -/
theorem P1APreparedStage3Output_piece.exists_disjoint_free_thinned_bases
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (δ : ∀ k : Q.S.κ, (Q.choosePunctures hCross hAway k).Sizes) :
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    ∃ (a' ρmax : Q.S.κ → ℝ) (N : Q.S.κ → Set M),
      (∀ k, Q.bandStart k < a' k ∧ a' k < 1/2) ∧
      (∀ k, 0<ρmax k ∧ ρmax k≤1) ∧
      (∀ k, IsCompact (N k)) ∧ Pairwise (Disjoint on N) ∧ LocallyFinite N ∧
      (∀ k, Disjoint (N k) (stage3WhitneyObstacle P Q.S.F')) ∧
      (∀ k, HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (N k)) ∧
      (∀ k ρ, 0<ρ → ρ≤ρmax k →
        ((Q.S.whitney k).extMap ∘ preparedThinMap ρ (a' k)) ''
          (handleToEuc4 '' {p : StandardHandle |
            ∀ j : Fin (C k).g, (δ k).1 j≤‖(p.1:Euc2)-(C k).u j‖}) ⊆ interior (N k)) := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  letI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  letI : CompactSpace StandardHandle := inferInstance
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let R (k : Q.S.κ) : Set StandardHandle := {p | ∀ j : Fin (C k).g, (δ k).1 j≤‖(p.1:Euc2)-(C k).u j‖}
  let A₀ (k : Q.S.κ) : Set StandardHandle := R k ∩ {p | (p.2:Euc2)=0}
  let A₁ : Set StandardHandle := {p | (1/2:ℝ)≤‖(p.1:Euc2)‖}
  let A (k : Q.S.κ) : Set M := (Q.S.whitney k).framing '' (A₀ k ∪ A₁)
  have hRcl (k : Q.S.κ) : IsClosed (R k) := by
    have hEq : R k = ⋂ j : Fin (C k).g,
        {p : StandardHandle | (δ k).1 j≤‖(p.1:Euc2)-(C k).u j‖} := by
      ext p
      simp [R]
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
  have hA₀cl (k : Q.S.κ) : IsClosed (A₀ k) :=
    (hRcl k).inter (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hA₁cl : IsClosed A₁ := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
  have hAcpt (k : Q.S.κ) : IsCompact (A k) :=
    ((hA₀cl k).union hA₁cl).isCompact.image (Q.S.whitney k).framing.continuous
  have hSub (k : Q.S.κ) : A k ⊆ range (Q.S.whitney k).framing := image_subset_range _ _
  have hAK (k : Q.S.κ) : Disjoint (A k) (stage3WhitneyObstacle P Q.S.F') :=
    (Q.S.whitney k).disjoint_K.mono_left (hSub k)
  have hZero (k : Q.S.κ) (p : StandardHandle) (hp : p ∈ A₀ k) :
      (Q.S.whitney k).framing p=(Q.S.whitney k).core p.1 := by
    have hEq : p.2=(⟨0,mem_closedBall_self zero_le_one⟩:ClosedD2) := Subtype.ext hp.2
    exact congrArg (Q.S.whitney k).framing (Prod.ext rfl hEq)
  have hBand (k : Q.S.κ) (p : StandardHandle) (hp : p∈A₁) :
      (Q.S.whitney k).framing p ∈ range (Q.S.outerCollar k).collarMap :=
    Q.protected_band_subset_collar k ⟨p,hp,rfl⟩
  have hAPW : Pairwise (Disjoint on A) := by
    intro k l hkl
    refine disjoint_left.mpr ?_
    rintro z ⟨p,hp,rfl⟩ ⟨q,hq,heq⟩
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · have hEq : (Q.S.whitney k).core p.1=(Q.S.whitney l).core q.1 := by
        rw [← hZero k p hp,← hZero l q hq]
        exact heq.symm
      have hSame := (C k).retained_core (δ k) p.1 l q.1 hp.1 hEq
      exact hkl (congrArg (fun z : Q.S.κ × ClosedD2 => z.1) hSame)
    · exact disjoint_left.mp (Q.foreign_core_clear k l hkl)
        ⟨p.1,(hZero k p hp).symm⟩ (heq ▸ hBand l q hq)
    · exact disjoint_left.mp (Q.foreign_core_clear l k hkl.symm)
        ⟨q.1,(hZero l q hq).symm⟩ (heq.symm ▸ hBand k p hp)
    · exact disjoint_left.mp (Q.S.outerCollar_pw hkl)
        (hBand k p hp) (heq ▸ hBand l q hq)
  have hALF : LocallyFinite A := Q.S.whitney_lf.subset hSub
  have hSmall (k : Q.S.κ) : HasControlDiameter r
      (chainControlRadius (stage4LoopFillRadius_A3 η_fill) 3 (by omega)) (A k) := by
    apply hasControlDiameter_mono_radius ?_ ((Q.S.whitney_small k).mono (hSub k))
    intro t
    exact chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η_fill)
      (N₁ := 3) (N₂ := 5) (by omega) (by omega) (by omega) t
  obtain ⟨N,hNcpt,hAN,hNK,hNPW,hNLF,hNsmall⟩ := exists_disjoint_controlled_compact_nbhds
    P.continuous_r P.proper_r Q.S.isClosed_obstacleW hAcpt hAK hAPW hALF hSmall
  have hChoose (k : Q.S.κ) : ∃ a' : ℝ, Q.bandStart k<a' ∧ a'<1/2 ∧
      (Q.S.whitney k).framing '' {p : StandardHandle | a'≤‖(p.1:Euc2)‖} ⊆ interior (N k) := by
    let U := (Q.S.whitney k).framing ⁻¹' interior (N k)
    have hU : IsOpen U := isOpen_interior.preimage (Q.S.whitney k).framing.continuous
    have hband : A₁ ⊆ U := fun p hp => hAN k ⟨p,Or.inr hp,rfl⟩
    obtain ⟨a',ha,ha',hsub⟩ :=
      exists_parameter_band_inside_open hU hband (Q.bandStart_lt_half k)
    exact ⟨a',ha,ha',fun z hz => by obtain ⟨p,hp,rfl⟩ := hz; exact hsub hp⟩
  choose a' ha ha' hBandN using hChoose
  have hWidth (k : Q.S.κ) : ∃ ρmax : ℝ, 0<ρmax ∧ ρmax≤1 ∧
      ∀ ρ, 0<ρ → ρ≤ρmax →
        ((Q.S.whitney k).extMap ∘ preparedThinMap ρ (a' k)) ''
          (handleToEuc4 '' R k) ⊆ interior (N k) := by
    let W := Q.S.whitney k
    let U := W.extMap ⁻¹' interior (N k)
    have hU : IsOpen U := isOpen_interior.preimage W.contMDiff_extMap.continuous
    have hCoreCpt : IsCompact (handleToEuc4 '' A₀ k) :=
      (hA₀cl k).isCompact.image isEmbedding_handleToEuc4.continuous
    have hCoreSub : handleToEuc4 '' A₀ k ⊆ U := by
      rintro _ ⟨p,hp,rfl⟩
      change W.extMap (handleToEuc4 p) ∈ interior (N k)
      rw [W.extMap_eq]
      exact hAN k ⟨p,Or.inl hp,rfl⟩
    obtain ⟨d,hd,hth⟩ := hCoreCpt.exists_thickening_subset_open hU hCoreSub
    let ρmax := min 1 (d/2)
    refine ⟨ρmax,lt_min zero_lt_one (half_pos hd),min_le_left _ _,?_⟩
    intro ρ hρ hρmax
    have hρ1 : ρ≤1 := hρmax.trans (min_le_left _ _)
    have hρd : ρ<d := hρmax.trans_lt ((min_le_right _ _).trans_lt (by linarith))
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    by_cases hge : a' k≤‖(p.1:Euc2)‖
    · let v' : ClosedD2 := ⟨thinNormalScale ρ (2*a' k) (2*‖(p.1:Euc2)‖) • (p.2:Euc2),by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (hρ.le.trans (thinNormalScale_bounds hρ1 _).1)]
        exact mul_le_one₀ (thinNormalScale_bounds hρ1 _).2 (norm_nonneg _)
          (mem_closedBall_zero_iff.mp p.2.2)⟩
      let p' : StandardHandle := (p.1,v')
      have heq : preparedThinMap ρ (a' k) (handleToEuc4 p) = handleToEuc4 p' :=
        preparedThinMap_product_eq_v3 ρ (a' k) p.1 p.2
      change W.extMap (preparedThinMap ρ (a' k) (handleToEuc4 p)) ∈ interior (N k)
      rw [heq,W.extMap_eq]
      exact hBandN k ⟨p',hge,rfl⟩
    · change preparedThinMap ρ (a' k) (handleToEuc4 p) ∈ U
      apply hth
      let p₀ : StandardHandle := (p.1,⟨0,mem_closedBall_self zero_le_one⟩)
      refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀,
        ⟨p₀,⟨hp,rfl⟩,rfl⟩,?_⟩
      rw [dist_eq_norm]
      change ‖preparedThinMap ρ (a' k) (euc2ProdToEuc4 ((p.1:Euc2),(p.2:Euc2))) -
        euc2ProdToEuc4 ((p.1:Euc2),0)‖<d
      rw [preparedThinMap_product_eq_v3,thinNormalScale_eq_rho (by linarith [ha' k] : 2*a' k<1)
        (by linarith [lt_of_not_ge hge])]
      have hn := norm_euc2ProdToEuc4_sub_le (p.1:Euc2) (ρ • (p.2:Euc2)) (p.1:Euc2) 0
      rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hρ] at hn
      exact (hn.trans (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp p.2.2))).trans_lt hρd
  choose ρmax hρmax hρmaxle hWidth using hWidth
  exact ⟨a',ρmax,N,fun k => ⟨ha k,ha' k⟩,fun k => ⟨hρmax k,hρmaxle k⟩,
    hNcpt,hNPW,hNLF,hNK,hNsmall,hWidth⟩

#print axioms P1APreparedStage3Output_piece.protected_band_subset_collar
#print axioms P1APreparedStage3Output_piece.exists_disjoint_free_thinned_bases

end Poincare4DModern.Core
