import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FixedRawGeometry5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The fixed raw geometry can be supplied with locally finite prepared
Whitney discs. A proper intermediate control is essential: zero control
by itself says nothing about whether a family of chosen discs escapes. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- Controlled sets around a locally finite anchor family escape locally
finitely for a proper control function and uniformly bounded radius. -/
theorem step3_locallyFinite_of_proper_control_anchors
    {M : Type*} [TopologicalSpace M] {χ : Type*}
    (r : M → HalfLine) (hr : IsProperMap r)
    (δ : ControlRadius) (hδ : ∀ t, δ t ≤ 1)
    (A F : χ → Set M)
    (hAlf : LocallyFinite A) (hAne : ∀ k, (A k).Nonempty)
    (hAF : ∀ k, A k ⊆ F k)
    (hFsmall : ∀ k, HasControlDiameter r δ (F k)) :
    LocallyFinite F := by
  intro x
  let U := r ⁻¹' Metric.ball (r x) 1
  have hU : U ∈ 𝓝 x := (Metric.isOpen_ball.preimage hr.continuous).mem_nhds
    (Metric.mem_ball_self zero_lt_one)
  let Z : Set HalfLine := {t | t.1 ≤ (r x).1 + 2}
  have hcZ : IsCompact Z := by
    have he : (Subtype.val : HalfLine → ℝ) '' Z = Icc 0 ((r x).1 + 2) := by
      ext t; constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.2,hz⟩
      · intro ht
        exact ⟨⟨t,ht.1⟩,ht.2,rfl⟩
    exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (he.symm ▸ isCompact_Icc)
  let K := r ⁻¹' Z
  have hc : IsCompact K := hr.isCompact_preimage hcZ
  refine ⟨U,hU,(hAlf.finite_nonempty_inter_compact hc).subset ?_⟩
  rintro k ⟨y,hy,hyU⟩
  obtain ⟨z,hz⟩ := hAne k
  have hy1 : dist (r y) (r x) < 1 := hyU
  have hz1 : dist (r y) (r z) < 1 :=
    lt_of_lt_of_le (hFsmall k y hy z (hAF k hz)) (hδ _)
  refine ⟨z,hz,?_⟩
  change (r z).1 ≤ (r x).1 + 2
  have hd : dist (r z) (r x) ≤ 2 := by
    calc
      dist (r z) (r x) ≤ dist (r z) (r y) + dist (r y) (r x) := dist_triangle _ _ _
      _ ≤ 2 := by rw [dist_comm (r z) (r y)]; linarith
  simp only [Subtype.dist_eq, Real.dist_eq] at hd
  linarith [(abs_le.mp hd).2]

/-- At a fixed proper scale the prepared disc family is locally finite
because every full disc framing contains its locally finite boundary. -/
theorem Step3PreparedNeckInput5D.disc_framing_locallyFinite
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {orient : SmoothOrientation4D M}
    {r : M → HalfLine} {δ : ControlRadius} {ι κ χ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅} {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}
    {C : SmoothOuterCollarSystem r (step3CollarRadius δ) ι κ χ belt att perm p pairX pairY}
    {Sbig : AnnularSphereCollarDualSystem r (step3CollarRadius δ) (ι ⊕ κ) χ}
    (I : Step3PreparedNeckInput5D orient C Sbig)
    (hr : IsProperMap r) (hδ : ∀ t, δ t ≤ 1) :
    LocallyFinite (fun k => Set.range (I.discCInf k).framing) := by
  let Z : χ → Set M := fun k => Set.range (C.b_int k).map
  have hZlf : LocallyFinite Z := C.φ_lf.subset fun k => by
    rintro x ⟨q,rfl⟩
    exact ⟨whitneyInnerParam q.1,
      whitneyModelOuterCollar_subset_outerThickOpen'
        (whitneyInnerParam_mem_outerCollar_of_attaching q),rfl⟩
  have hZne : ∀ k, (Z k).Nonempty := by
    let a : BoundaryS1 := ⟨WithLp.toLp 2 ![(1:ℝ),0],by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num⟩
    let q : attachingRegion :=
      ⟨(boundaryS1ToD2 a,⟨0,mem_closedBall_self zero_le_one⟩), a.2⟩
    exact fun k => ⟨(C.b_int k).map q,⟨q,rfl⟩⟩
  have hZsub : ∀ k, Z k ⊆ Set.range (I.discCInf k).framing := by
    intro k
    rintro x ⟨q,rfl⟩
    exact ⟨q.1,(I.discCInf k).agrees_boundary q⟩
  exact step3_locallyFinite_of_proper_control_anchors r hr δ hδ Z _
    hZlf hZne hZsub I.disc_small

section Raw
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ_in : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ_in}
  {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {orient : SmoothOrientation4D M}
  (A : BKKPR20Step2Data5D hU Wctrl orient)
  {χ : Type} {p : A.ι → M} {pairX : χ → A.ι} {pairY : χ → A.κ}
  (F : Step3LocallyFiniteGeometry5D A.belt A.att A.perm p pairX pairY)
  (hSP : IsSmoothStablyParallelizable4D M)

set_option maxHeartbeats 800000 in
/-- Prepare the same chosen fixed raw collars using a proper intermediate
control, and then forget the control without forgetting local finiteness
of the resulting geometrically fixed prepared discs. -/
theorem exists_step3_fixedRawPreparedInput_locallyFinite :
    let X := step3_fixedRawGeometry A F hSP
    ∃ I : Step3PreparedNeckInput5D orient X.C X.S_big,
      LocallyFinite (fun k => Set.range (I.discCInf k).framing) := by
  classical
  let X := step3_fixedRawGeometry A F hSP
  obtain ⟨b,hb,hbp,_,hfill₀⟩ := exists_middleLevel_const_loop_filling_5d Wctrl
    (reindexRegular23Cobordism5D A.R A.eι A.eκ) A.ctrl eU
  obtain ⟨r,hr,hrp,hsmall,hpair⟩ := exists_step3_control_for_locallyFinite_compact_family
    b (isProperMap_iff_tendsto_cocompact.2 ⟨hb,hbp⟩) F.K F.compact F.lf
    (4 * (A.ctrl.K : ℝ) + 2) step3RawScale
  have hCsmall : ∀ k : χ, HasControlDiameter r
      (chainControlRadius (step3CollarRadius step3RawScale) 4 (by omega))
      (X.C.φ k '' whitneyModelOuterThickOpen) := fun k x hx y hy =>
    lt_of_lt_of_le (hsmall (F.coll k) x (F.coll_sub k (X.hsub k hx))
      y (F.coll_sub k (X.hsub k hy))) (min_le_right _ _)
  let C := X.C.recontrol_step3 hCsmall
  have hφ : ∀ k : χ, HasControlDiameter r (chainControlRadius step3RawScale 4 (by omega))
      (C.φ k '' whitneyModelOuterThickOpen) := fun k x hx y hy =>
    lt_of_lt_of_le (hsmall (F.coll k) x (F.coll_sub k (X.hsub k hx))
      y (F.coll_sub k (X.hsub k hy))) (min_le_left _ _)
  have hsphsmall : ∀ i, HasControlDiameter r
      (minControlRadius (chainControlRadius step3RawScale 4 (by omega))
        (chainControlRadius (step3CollarRadius step3RawScale) 4 (by omega)))
      (Set.range (SmoothOuterCollarSystem.sph A.belt A.att i).framing) :=
    fun i x hx y hy => hsmall (F.sph i) x (F.sph_sub i hx) y (F.sph_sub i hy)
  have hdualsmall : ∀ i, HasControlDiameter r
      (minControlRadius (chainControlRadius step3RawScale 4 (by omega))
        (chainControlRadius (step3CollarRadius step3RawScale) 4 (by omega)))
      (Set.range (F.J.dual i).framing) :=
    fun i x hx y hy => hsmall (F.dual i) x (F.dual_sub i hx) y (F.dual_sub i hy)
  have hhit_out : ∀ i, (SmoothOuterCollarSystem.sph A.belt A.att i).core (F.J.s_dual i) ∉
      (⋃ j ∈ ({j : A.ι ⊕ A.κ | j ≠ i} : Set (A.ι ⊕ A.κ)),
        Set.range (SmoothOuterCollarSystem.sph A.belt A.att j).core) ∪
      ⋃ k : χ, closure (C.φ k '' whitneyModelOuterThickOpen) := by
    intro i hi
    exact F.J.hit_out i ((union_subset_union Subset.rfl
      (iUnion_mono fun k => closure_mono (X.hsub k))) hi)
  have huniq : ∀ (i : A.ι ⊕ A.κ) (x : SphereS2),
      (F.J.dual i).core x ∈
        (⋃ j, Set.range (SmoothOuterCollarSystem.sph A.belt A.att j).core) ∪
          ⋃ k, C.φ k '' whitneyModelOuterThickOpen → x = F.J.pole i := by
    intro i x hx
    exact F.J.unique_hit i x ((union_subset_union Subset.rfl (iUnion_mono X.hsub)) hx)
  obtain ⟨Ssys,Sbig,hs,hc,hbs,hbc⟩ :=
    exists_annularSphereCollarDualSystem_pair_of_geometricDuals hr step3RawScale C hφ
      A.combinedSphere_injective A.combinedSphere_bijective_fderiv hsphsmall
      A.combinedSphere_core_locallyFinite A.combinedSphere_core_inter_finite
      F.J.dual hdualsmall F.J.s_dual F.J.pole F.J.hit hhit_out huniq F.J.transverse
  have hObs : X.S_big.ObsAll = Sbig.ObsAll := by
    unfold AnnularSphereCollarDualSystem.ObsAll AnnularSphereCollarDualSystem.ObsSph
      AnnularSphereCollarDualSystem.ObsCol
    rw [X.hbs,hbs]
    simp only [X.hbc,hbc] <;> rfl
  have hfill : ∀ γ : C(BoundaryS1,M),
      ∃ G : C(ClosedD2,M), (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1, dist (r (G u)) (r (γ z)) <
          min (chainControlRadius step3RawScale 4 (by omega) (r (G u)))
            (chainControlRadius (step3CollarRadius step3RawScale) 4 (by omega) (r (G u))) := by
    intro γ
    obtain ⟨G,hG,hnear⟩ := hfill₀ γ
    refine ⟨G,hG,fun u => ?_⟩
    obtain ⟨z,hz⟩ := hnear u
    exact ⟨z,hpair _ _ hz⟩
  obtain ⟨I⟩ := exists_preparedNeckInput_4d hr orient C hφ Ssys hs hc
    Sbig hbs hbc hfill X.hSpin
  have hlf := I.disc_framing_locallyFinite
    (isProperMap_iff_tendsto_cocompact.2 ⟨hr,hrp⟩) (fun _ => le_rfl)
  let I₀ := I.recontrol_step3 C Sbig X.S_big
    (fun _ => step3_zero_controlDiameter _ _) hObs
    (fun _ => step3_zero_controlDiameter _ _) (fun _ => step3_zero_controlDiameter _ _)
  exact ⟨I₀,hlf⟩

end Raw

#print axioms step3_locallyFinite_of_proper_control_anchors
#print axioms Step3PreparedNeckInput5D.disc_framing_locallyFinite
#print axioms exists_step3_fixedRawPreparedInput_locallyFinite

end Poincare4DModern.Outer
