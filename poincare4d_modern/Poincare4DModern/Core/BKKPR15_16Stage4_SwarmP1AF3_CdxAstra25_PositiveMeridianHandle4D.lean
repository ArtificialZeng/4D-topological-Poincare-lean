import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveMeridianImmersion4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProductFramingFill4D

/-! Extending the prescribed full annular collar while fixing the entire
zero section of a child handle. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private productRetract continuous_productRetract productRetract_side productRetract_core
  productRetract_image fillScale diskZero from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProductFramingFill4D

private theorem not_locally_injective_on_collapsed_fibre {M : Type*}
    (H : StandardHandle → M) (hf : ∀ w : ClosedD2, H (diskZero,w) = H (diskZero,diskZero)) :
    ¬ ∃ U ∈ 𝓝 ((⟨0,mem_closedBall_self zero_le_one⟩,⟨0,mem_closedBall_self zero_le_one⟩) : StandardHandle), Set.InjOn H U := by
  rintro ⟨U,hU,hInj⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  let a := min 1 r / 2
  have ha : 0 < a := half_pos (lt_min zero_lt_one hr)
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith [min_le_left (1:ℝ) r]
  have har : a < r := by dsimp [a]; linarith [min_le_right (1:ℝ) r]
  have hn : ‖a • torusBaseE0‖ = a := by
    rw [norm_smul,Real.norm_of_nonneg ha.le,norm_torusBaseE0,mul_one]
  let w : ClosedD2 := ⟨a • torusBaseE0,mem_closedBall_zero_iff.mpr (hn.trans_le ha₁)⟩
  have hw : (diskZero,w) ∈ U := by
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    change dist (a • torusBaseE0) 0 < r
    rwa [dist_zero_right,hn]
  have h := congrArg (fun q : StandardHandle => ‖q.2.1‖) (hInj hw (mem_of_mem_nhds hU) (hf w))
  change ‖a • torusBaseE0‖ = ‖(0:Euc2)‖ at h
  rw [hn,norm_zero] at h
  exact ha.ne' h

/-- The whole outer collar and the complete zero section extend together.
The extension adds no image points beyond the given disk and collar.
Its central normal fiber collapses, obstructing local injectivity there. -/
theorem cdxAstra25_prescribed_collar_and_core {M : Type*} [TopologicalSpace M]
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (f : C(ClosedD2,M)) (E : StandardHandle → M)
    (hc : ContinuousOn E {p : StandardHandle | a ≤ ‖p.1.1‖})
    (he : ∀ u : ClosedD2, a ≤ ‖u.1‖ → E (u,⟨0,mem_closedBall_self zero_le_one⟩) = f u) :
    ∃ H : C(StandardHandle,M), (∀ u : ClosedD2, H (u,⟨0,mem_closedBall_self zero_le_one⟩) = f u) ∧
      (∀ p : StandardHandle, a ≤ ‖p.1.1‖ → H p = E p) ∧
      Set.range H = Set.range f ∪ E '' {p : StandardHandle | a ≤ ‖p.1.1‖} ∧
      (∀ w : ClosedD2, H (⟨0,mem_closedBall_self zero_le_one⟩,w) = f ⟨0,mem_closedBall_self zero_le_one⟩) ∧
      ¬ ∃ U ∈ 𝓝 ((⟨0,mem_closedBall_self zero_le_one⟩,⟨0,mem_closedBall_self zero_le_one⟩) : StandardHandle), Set.InjOn H U := by
  classical
  let k (u : ClosedD2) := max a ‖u.1‖
  have hkp (u : ClosedD2) : 0 < k u := ha.trans_le (le_max_left ..)
  have hkle (u : ClosedD2) : k u ≤ 1 := max_le ha' (norm_le_one_of_closedD2 u)
  have hk : Continuous k := continuous_const.max continuous_subtype_val.norm
  let shrink (u : ClosedD2) : ClosedD2 :=
    ⟨(k u)⁻¹ • u.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hkp u).le),inv_mul_eq_div]
      exact (div_le_one (hkp u)).mpr (le_max_right ..))⟩
  have hs : Continuous shrink := ((hk.inv₀ (fun u => (hkp u).ne')).smul continuous_subtype_val).subtype_mk _
  let t (p : StandardHandle) := productRetract (shrink p.1,p.2)
  have ht : Continuous t := continuous_productRetract.comp ((hs.comp continuous_fst).prodMk continuous_snd)
  let R (p : StandardHandle) : StandardHandle :=
    (⟨(k p.1) • (t p).1.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (hkp _).le]
      exact (mul_le_mul_of_nonneg_left (norm_le_one_of_closedD2 _) (hkp _).le).trans
        (by simpa using hkle p.1))⟩,(t p).2)
  have hR : Continuous R :=
    (((hk.comp continuous_fst).smul (continuous_subtype_val.comp ht.fst)).subtype_mk _).prodMk ht.snd
  have hinv (u : ClosedD2) : (k u) • (shrink u).1 = u.1 := by
    simp [shrink,smul_smul,(hkp u).ne']
  have hcore (u : ClosedD2) : R (u,diskZero) = (u,diskZero) := by
    have ht0 : t (u,diskZero) = (shrink u,diskZero) := productRetract_core _
    apply Prod.ext
    · apply Subtype.ext
      change (k u) • (t (u,diskZero)).1.1 = u.1
      rw [ht0]; exact hinv u
    · change (t (u,diskZero)).2 = diskZero
      rw [ht0]
  have hcoll (p : StandardHandle) (hp : a ≤ ‖p.1.1‖) : R p = p := by
    have hside : (shrink p.1,p.2) ∈ attachingRegion := by
      apply mem_sphere_zero_iff_norm.mpr
      change ‖(k p.1)⁻¹ • p.1.1‖ = 1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hkp _).le)]
      change (max a ‖p.1.1‖)⁻¹ * ‖p.1.1‖ = 1
      rw [max_eq_right hp,inv_mul_cancel₀ (ha.trans_le hp).ne']
    have ht0 : t p = (shrink p.1,p.2) := productRetract_side ⟨_,hside⟩
    apply Prod.ext
    · apply Subtype.ext
      change (k p.1) • (t p).1.1 = p.1.1
      rw [ht0]; exact hinv p.1
    · change (t p).2 = p.2
      rw [ht0]
  let A := {p : StandardHandle | p.2 = diskZero}
  let T := {p : StandardHandle | a ≤ ‖p.1.1‖}
  have hcover (p : StandardHandle) : R p ∈ A ∪ T := by
    rcases productRetract_image (shrink p.1,p.2) with hp | hp
    · have ht0 : ‖(t p).1.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp
      right
      change a ≤ ‖(k p.1) • (t p).1.1‖
      rw [norm_smul,Real.norm_of_nonneg (hkp _).le,ht0,mul_one]
      exact le_max_left ..
    · exact Or.inl hp
  let g (p : StandardHandle) := if p ∈ T then E p else f p.1
  have gcore (u : ClosedD2) : g (u,diskZero) = f u := by
    by_cases h : a ≤ ‖u.1‖ <;> simp [g,T,h,he u]
  have gcoll (p : StandardHandle) (hp : p ∈ T) : g p = E p := ite_eq_left hp
  have hgA : ContinuousOn g A := by
    apply (f.continuous.comp continuous_fst).continuousOn.congr
    rintro ⟨u,v⟩ (hv : v = diskZero)
    subst v; exact gcore u
  have hgT : ContinuousOn g T := hc.congr gcoll
  have hA : IsClosed A := isClosed_eq continuous_snd continuous_const
  have hT : IsClosed T := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
  let H : C(StandardHandle,M) := ⟨g ∘ R,(hgA.union_of_isClosed hgT hA hT).comp_continuous hR hcover⟩
  have hf (u : ClosedD2) : H (u,diskZero) = f u := by change g (R _) = _; rw [hcore,gcore]
  have hE (p : StandardHandle) (hp : p ∈ T) : H p = E p := by change g (R _) = _; rw [hcoll p hp,gcoll p hp]
  have hflat (w : ClosedD2) : H (diskZero,w) = f diskZero := by
    have hu : shrink diskZero = diskZero := by apply Subtype.ext; simp [shrink,diskZero]
    have ht0 : (t (diskZero,w)).1 = diskZero := by
      apply Subtype.ext
      change (fillScale (shrink diskZero,w))⁻¹ • (shrink diskZero).1 = (0:Euc2)
      simp [hu,diskZero]
    have ht2 : (t (diskZero,w)).2 = diskZero :=
      (productRetract_image (shrink diskZero,w)).resolve_left fun h => by
        have he : ‖(t (diskZero,w)).1.1‖ = 1 := mem_sphere_zero_iff_norm.mp h
        rw [ht0] at he; norm_num [diskZero] at he
    have hre : R (diskZero,w) = (diskZero,diskZero) := by
      apply Prod.ext
      · apply Subtype.ext; change k diskZero • (t (diskZero,w)).1.1 = (0:Euc2); simp [ht0,diskZero]
      · exact ht2
    change g (R (diskZero,w)) = _
    rw [hre,gcore]
  refine ⟨H,hf,hE,Subset.antisymm ?_ ?_,hflat,
    not_locally_injective_on_collapsed_fibre H (fun w => (hflat w).trans (hflat diskZero).symm)⟩
  · rintro _ ⟨p,rfl⟩
    rcases hcover p with h | h
    · have hr : R p = ((R p).1,diskZero) := Prod.ext rfl h
      exact Or.inl ⟨_,(gcore (R p).1).symm.trans (congrArg g hr.symm)⟩
    · exact Or.inr ⟨R p,h,(gcoll _ h).symm⟩
  · rintro _ (⟨u,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact ⟨(u,diskZero),hf u⟩
    · exact ⟨p,hE p hp⟩

#print axioms cdxAstra25_prescribed_collar_and_core
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}


private abbrev rim (q : StandardHandle) := euc2ProdToEuc4 ((3/2:ℝ) • q.1.1,q.2.1)

private theorem rim_mem (q : StandardHandle) (hq : 2/3 ≤ ‖q.1.1‖) :
    rim q ∈ cdx25B_annulus := by
  simp only [rim,cdx25B_annulus,mem_ofPred_eq,euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul]
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
  exact ⟨by linarith,by linarith [norm_le_one_of_closedD2 q.1],norm_le_one_of_closedD2 q.2⟩

private theorem rim_image :
    rim '' {q : StandardHandle | 2/3 ≤ ‖q.1.1‖} = cdx25B_annulus := by
  refine Subset.antisymm (image_subset_iff.mpr rim_mem) ?_
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := hz
  let u := (2/3:ℝ) • (euc4ToEuc2Prod z).1
  have hu : ‖u‖ = (2/3) * ‖(euc4ToEuc2Prod z).1‖ := by
    change ‖(2/3:ℝ) • (euc4ToEuc2Prod z).1‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
  let q : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr (by rw [hu]; linarith)⟩,
    ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr h₃⟩)
  refine ⟨q,show 2/3 ≤ ‖u‖ by rw [hu]; linarith,?_⟩
  change euc2ProdToEuc4 ((3/2:ℝ) • ((2/3:ℝ) • _),_) = _
  rw [smul_smul,show (3/2:ℝ)*(2/3) = 1 by norm_num,one_smul,euc2ProdToEuc4_euc4ToEuc2Prod]

/-- The B handle at a supplied positive-genus index has a continuous extension
with the exact regular annulus on its entire outer collar, including every
normal fiber. Its prescribed zero section is a smooth self-transverse
immersion on the disk with only finitely many double-point parameters.
The chosen continuous extension collapses the central normal fiber. -/
theorem cdxAstra25_positive_meridian_handle
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    ∃ (d : ℝ) (H : C(StandardHandle,M)) (g : Euc2 → M) (Vg : Set Euc2),
      let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
      0 < d ∧ d ≤ 1/16 ∧ IsOpen Vg ∧ ClosedD2 ⊆ Vg ∧
      ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ g Vg ∧
      (∀ u : ClosedD2, H (u,⟨0,mem_closedBall_self zero_le_one⟩) = g u.1) ∧
      (∀ q : StandardHandle, 2/3 ≤ ‖q.1.1‖ →
        H q = L (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1,q.2.1))) ∧
      (∀ q : attachingRegion, H q.1 = ((B.branch x).bB j).map q) ∧
      Set.range H = g '' ClosedD2 ∪ L '' cdx25B_annulus ∧
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range H) ∧
      Disjoint (Set.range H) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      Disjoint (H '' {q : StandardHandle | 2/3 ≤ ‖q.1.1‖ ∧ ‖q.1.1‖ < 1})
        (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (H '' {q : StandardHandle | 2/3 ≤ ‖q.1.1‖})
        (⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
      {q : Euc2 × Euc2 | q.1 ∈ ClosedD2 ∧ q.2 ∈ ClosedD2 ∧ q.1 ≠ q.2 ∧ g q.1 = g q.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ w : ClosedD2, H (⟨0,mem_closedBall_self zero_le_one⟩,w) = g 0) ∧
      ¬ ∃ U ∈ 𝓝 ((⟨0,mem_closedBall_self zero_le_one⟩,⟨0,mem_closedBall_self zero_le_one⟩) : StandardHandle), Set.InjOn H U := by
  intro p F
  obtain ⟨d,g,Vg,hd,hd',hVg,hsub,hg,he,hbd,hGO,hGS,hImm,hTr,hFin,hInt,hCar,hExc,hSize,hFullBdy⟩ :=
    cdxAstra25_positive_meridian_immersion B x j
  let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
  let E : StandardHandle → M := L ∘ rim
  let f : C(ClosedD2,M) := ⟨fun u => g u.1,hg.continuousOn.comp_continuous continuous_subtype_val
    (fun z => hsub z.2)⟩
  let A := {q : StandardHandle | 2/3 ≤ ‖q.1.1‖}
  have hc : ContinuousOn E A := by
    have h := cdxUltra25_actual_wide_meridianExitAnnulus GN B x j hd hd'
    have hcoord : Continuous rim := continuous_euc2ProdToEuc4.comp
      (((continuous_subtype_val.comp continuous_fst).const_smul (3/2:ℝ)).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact h.2.2.1.continuousOn.comp hcoord.continuousOn fun q hq => h.2.1 (rim_mem q hq)
  obtain ⟨H,hcore,hcoll,hR,hflat,hNI⟩ := cdxAstra25_prescribed_collar_and_core
    (a := 2/3) (by norm_num) (by norm_num) f E hc (fun u hu => (he u.1 hu (norm_le_one_of_closedD2 u)).symm)
  have hr : Set.range H = g '' ClosedD2 ∪ L '' cdx25B_annulus := by
    rw [hR,show E = L ∘ rim from rfl,image_comp,rim_image]
    congr 1
    ext m
    constructor
    · rintro ⟨v,rfl⟩; exact ⟨v.1,v.2,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact ⟨⟨v,hv⟩,rfl⟩
  have ht (q : StandardHandle) (hq : q ∈ A) : H q ∈ L '' cdx25B_annulus :=
    ⟨_,rim_mem q hq,(hcoll q hq).symm⟩
  have hz : ((g '' ClosedD2) ∩ L '' cdx25B_annulus).Nonempty := by
    let z : BoundaryS1 := ⟨torusBaseE0,mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
    let q : StandardHandle := (boundaryS1ToD2 z,diskZero)
    have hq : 2/3 ≤ ‖q.1.1‖ := by change 2/3 ≤ ‖torusBaseE0‖; rw [norm_torusBaseE0]; norm_num
    exact ⟨H q,⟨_,(boundaryS1ToD2 z).2,(hcore _).symm⟩,ht q hq⟩
  have hsz := extra05E_hasControlDiameter_union_weighted (extra05E_r1CapRadius_one_lipschitz η_fill)
    (c₁ := 1/8) (c₂ := 1/8) (by norm_num) (by norm_num)
    (fun t => (cdx25B_directMerRadius_eq η_fill t).le)
    (fun t => by linarith [cdx25B_native_cap_weight η_fill t,(extra05_r1CapRadius η_fill).pos t])
    (by norm_num) hGS hSize hz
  refine ⟨d,H,g,Vg,hd,hd',hVg,hsub,hg,hcore,hcoll,?_,hr,(by rw [hr]; exact hsz),?_,?_,?_,hImm,hTr,hFin,hInt,hflat,hNI⟩
  · intro q
    have hq := mem_sphere_zero_iff_norm.mp q.2
    exact (hcoll q.1 (by rw [hq]; norm_num)).trans (hFullBdy q)
  · rw [hr]
    exact hGO.union_left (hExc.mono_right subset_union_left)
  · refine hCar.mono_left ?_
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨_,⟨(rim_mem q hq.1).1,?_,(rim_mem q hq.1).2.2⟩,(hcoll q hq.1).symm⟩
    change ‖(euc4ToEuc2Prod (rim q)).1‖ < 3/2
    rw [rim,euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
    linarith [hq.2]
  · refine (hExc.mono_right subset_union_right).mono_left ?_
    rintro _ ⟨q,hq,rfl⟩
    exact ht q hq

#print axioms cdxAstra25_positive_meridian_handle
end Poincare4DModern.Core
