import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D

/-! The wide joint witness has an intrinsic seam restriction. Its
changed-region carrier cannot contain the entire end shell. This is
tested on the actual glued torus along the radial neck interval, not
on a hypothetical factory. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5
open scoped Manifold ContDiff Classical

section Model

/-- At the same input parameter, the wide A end and the original B end
have opposite nonzero normal coordinates. The angular bump does not
modify those coordinates. -/
theorem cdxUltra25B_wideA_ne_oldB
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z ≠
      s2bShellPinched true τ φ s ε_s ε_t0 ε_t1 sgn z := by
  obtain ⟨θ,ϕ,w,hθ,hϕ,hw,rfl⟩ := hz
  have hw0 : |w 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans_lt (hw.trans_lt (by norm_num))
  have hw1 : |w 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans_lt (hw.trans_lt (by norm_num))
  have hϕ' : ‖s2bPinch2D ϕ‖ = 1 := by rw [norm_s2bPinch2D,hϕ]
  let R := 1 + ε_s + ε_t0 * (tgReflY2D (!sgn) w) 0
  let U := R • rotAngle2D s (s2bPinch2D ϕ)
  let A := rotAngle2D (τ + ε_t1 * (tgReflY2D (!sgn) w) 1) torusAntiE0
  let B := rotAngle2D φ (-θ)
  have hwr : |(tgReflY2D (!sgn) w) 0| < 5/4 := by
    calc
      _ ≤ ‖tgReflY2D (!sgn) w‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ _
      _ = ‖w‖ := tgReflY2D_norm _ _
      _ < 5/4 := hw.trans_lt (by norm_num)
  have hR : 1 < R ∧ R < 17/16 := ⟨(hp.rad_bounds hwr).1,(hp.rad_bounds hwr).2.2⟩
  have hUn : ‖U‖ = R := by
    dsimp [U]; rw [norm_smul,Real.norm_of_nonneg (by linarith [hR.1]),norm_rotAngle2D,hϕ',mul_one]
  have hU0 : |U 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le U 0).trans_lt (hUn ▸ by linarith [hR.2])
  have hU1 : |U 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le U 1).trans_lt (hUn ▸ by linarith [hR.2])
  have hA : ‖A‖ = 1 := by dsimp [A]; rw [norm_rotAngle2D,norm_torusAntiE0]
  have hB : ‖B‖ = 1 := by dsimp [B]; rw [norm_rotAngle2D,norm_neg,hθ]
  have hEA : s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ ϕ w) =
      torusThickMap A B U := by
    unfold s2bShellPinched
    rw [s2bPinchTorus_on_thick hw1]
    exact s2bShellMidA_on_thick _ _ _ _ _ _ _ hθ hϕ' hw0 hw1
  have hEB : s2bShellPinched true τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ ϕ w) =
      torusThickMap B A (-U) := by
    unfold s2bShellPinched
    rw [s2bPinchTorus_on_thick hw1]
    change s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ (s2bPinch2D ϕ) w) = _
    rw [s2bShellMidB_on_thick _ _ _ _ _ _ _ hθ hϕ' hw0 hw1]
    simp only [U,R,A,B,neg_smul]
  unfold cdxUltra25_widePinchedA
  rw [Function.comp_apply,hEA,hEB,cdxUltra25_wideAngularTwist_on_thick _ hA hB hU0 hU1]
  intro he
  have hAw : ‖rotAngle2D ((Real.pi / 2 + 1 / 8) * cdxUltra25_wideAngleBump (U 1)) A‖ = 1 := by
    rw [norm_rotAngle2D,hA]
  have hneg0 : |(-U) 0| < 2 := by simpa only [PiLp.neg_apply,abs_neg] using hU0
  have hneg1 : |(-U) 1| < 2 := by simpa only [PiLp.neg_apply,abs_neg] using hU1
  have h := congrArg torusThickInvV he
  rw [(torusThickInv_leftInverse_open hAw hB hU0 hU1).2.2.1,
    (torusThickInv_leftInverse_open hB hA hneg0 hneg1).2.2.1] at h
  have hzero : U = 0 := by
    ext i
    have hi := congrArg (fun v : Euc 2 => v i) h
    simp only [PiLp.neg_apply] at hi
    simp only [PiLp.zero_apply]
    linarith
  rw [hzero,norm_zero] at hUn
  linarith [hR.1]

end Model

section Actual

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}
  {ρ : Qv.Q.S.κ → ℝ}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {W : CdxUltra25WideGlobalPlan Sel V ρ}

/-- Any actual glued wide neck has an end point outside the changed
region: the seam is on the generic core, whereas the outer endpoint
lies in the end shell. A continuous arc cannot cross between two
disjoint closed carriers. -/
theorem cdxUltra25B_wide_end_not_all_changed
    (GN : CdxUltra25WideGluedNeckAndOuterData W) (p : S2BPuncIdx Sel) :
    ¬ (cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1 '' swarmFullThickTorus4D ⊆ W.Z) := by
  intro hEndZ
  let D := GN.glued p
  let a : ℝ := GN.ρ_cap p
  have ha : 0 < a := GN.hρcap0 p
  have ha' : a ≤ D.ρ_max := GN.hρcap_le_max p
  let I : Set ℝ := Icc (1/4) (5/16)
  let L : ℝ → Euc4 := fun t => euc2ProdToEuc4 (t • torusBaseE0,0)
  let H : ℝ → M := fun t => D.torusMap a (torusChordMap (L t))
  have hLc : Continuous L :=
    continuous_euc2ProdToEuc4.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
  have hnorm (t : ℝ) (ht : t ∈ I) : ‖(euc4ToEuc2Prod (L t)).1‖ = t := by
    dsimp [L]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by linarith [ht.1])]
    rw [norm_torusBaseE0,mul_one]
  have hL2 (t : ℝ) : (euc4ToEuc2Prod (L t)).2 = 0 :=
    congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (t • torusBaseE0,0))
  have hMod (t : ℝ) (ht : t ∈ I) : torusChordMap (L t) ∈ modelPuncturedTorus4D :=
    torusChordMap_mem_modelPuncturedTorus4D (by rw [hnorm t ht]; exact ht.1)
      (by rw [hnorm t ht]; linarith [ht.2]) (by rw [hL2]; simp)
  have hInv (t : ℝ) (ht : t ∈ I) :
      torusChordMap (L t) ∈ torusChordOpenDom ∧ torusChordInv (torusChordMap (L t)) = L t :=
    torusChordInv_torusChordMap (by rw [hnorm t ht]; linarith [ht.2]) (by rw [hL2]; norm_num)
  have hHc : ContinuousOn H I :=
    (D.htor_cd ha ha').continuousOn.comp
      (contDiffOn_torusChordMap.continuousOn.comp hLc.continuousOn
        (fun t ht => by change ‖(euc4ToEuc2Prod (L t)).1‖ < 2; rw [hnorm t ht]; linarith [ht.2]))
      (fun t ht => D.htor_dom ha ha' (hMod t ht))
  have hCover : H '' I ⊆ D.K_neck ∪ W.Z := by
    rintro _ ⟨t,ht,rfl⟩
    exact (union_subset_union subset_rfl hEndZ) (D.himg_sub ha ha' ⟨_,hMod t ht,rfl⟩)
  have hSeam : (1/4 : ℝ) ∈ I := by constructor <;> norm_num
  have hOuter : (5/16 : ℝ) ∈ I := by constructor <;> norm_num
  have hOut : H (5/16) ∈ W.Z := by
    have hNot : ¬ (torusChordMap (L (5/16)) ∈ torusChordOpenDom ∧
        ‖(euc4ToEuc2Prod (torusChordInv (torusChordMap (L (5/16))))).1‖ < 5/16) := by
      rintro ⟨_,ht⟩
      rw [(hInv _ hOuter).2,hnorm _ hOuter] at ht
      exact (lt_irrefl _ ht)
    have hMem := D.houter_torus_sub ha ha' _ (hMod _ hOuter) hNot
    have hM : H (5/16) ∈ GN.outerShell p := by
      rw [GN.hOuter_eq]
      exact hMem
    exact hEndZ (GN.hOuter_sub_shell p hM)
  have hSeamCore : H (1/4) ∈ Set.range (G.C p.1).disc.core := by
    let q : Euc 2 := (1/4 : ℝ) • torusBaseE0
    have hq : ‖q‖ = 1/4 := by dsimp [q]; rw [norm_smul,norm_torusBaseE0,Real.norm_eq_abs]; norm_num
    have hu : ‖swarmNeckU D.b_q q‖ = 1 := by
      unfold swarmNeckU
      rw [tgReflX2D_norm,norm_smul,hq,Real.norm_eq_abs]
      norm_num
    have hc := (D.houter_collar ha ha' q 0 (by rw [hq]; norm_num)
      (by rw [hq]; norm_num) (by simp)).2
    have hEq : H (1/4) =
        (G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1 + D.r • swarmNeckU D.b_q q,0)) := by
      change D.torusMap a (torusChordMap (euc2ProdToEuc4 (q,0))) = _
      rw [hc]
      simp only [s2bPlanFStart,smul_zero]
      change (G.C p.1).disc.extMap (euc2ProdToEuc4
        (p.2.1.1 + (euc4ToEuc2Prod (euc2ProdToEuc4 (D.r • swarmNeckU D.b_q q,0))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (D.r • swarmNeckU D.b_q q,0))).2)) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hU : ‖p.2.1.1 + D.r • swarmNeckU D.b_q q‖ ≤ 1 := by
      calc
        _ ≤ ‖p.2.1.1‖ + ‖D.r • swarmNeckU D.b_q q‖ := norm_add_le _ _
        _ = ‖p.2.1.1‖ + D.r := by rw [norm_smul,Real.norm_of_nonneg D.hr_pos.le,hu,mul_one]
        _ ≤ 1 := by linarith [W.old.hrH_in p,D.hr_lt_rH,D.hr_pos]
    let u : ClosedD2 := ⟨_,mem_closedBall_zero_iff.mpr hU⟩
    refine ⟨u,?_⟩
    rw [hEq]
    exact (discCoreMap4D_eq_core _ u).symm
  have hSeamZ : H (1/4) ∉ W.Z := by
    intro hz
    exact Set.disjoint_left.mp W.hZclear hz (mem_iUnion.mpr ⟨p.1,Or.inl hSeamCore⟩)
  have hSeamK : H (1/4) ∈ D.K_neck := by
    rcases hCover ⟨_,hSeam,rfl⟩ with h | h
    · exact h
    · exact (hSeamZ h).elim
  have hPc : IsPreconnected (H '' I) := (isPreconnected_Icc).image H hHc
  obtain ⟨m,_,hmK,hmZ⟩ := isPreconnected_closed_iff.mp hPc D.K_neck W.Z
    D.hK_compact.isClosed W.hZclosed hCover ⟨_,⟨_,hSeam,rfl⟩,hSeamK⟩ ⟨_,⟨_,hOuter,rfl⟩,hOut⟩
  exact Set.disjoint_left.mp (GN.hKneck_disj_highBand p) hmK hmZ

/-- Thus every puncture of a genuine wide glued witness has at least
one parameter where its old and wide end maps coincide in the ambient
manifold. -/
theorem cdxUltra25B_wide_end_coincides_at_some_parameter
    (GN : CdxUltra25WideGluedNeckAndOuterData W) (p : S2BPuncIdx Sel) :
    ∃ z ∈ swarmFullThickTorus4D,
      cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1 z =
        s2bPlanTEnd W.old p (GN.glued p).sgnV1 z := by
  by_contra! hn
  apply cdxUltra25B_wide_end_not_all_changed GN p
  rintro _ ⟨z,hz,rfl⟩
  exact W.changed p _ z (s2b_fullThick_sub_openDom hz) (hn z hz)

/-- A B partner in the actual joint wide witness forces a collision of
distinct coordinates under its Stage-1 end map. In particular, if the
old and wide images are both in the given injective Voronoi chart, a
B partner cannot be represented by this wide interface. -/
theorem cdxUltra25B_wide_B_forces_coordinate_escape
    (GN : CdxUltra25WideGluedNeckAndOuterData W) (p : S2BPuncIdx Sel)
    (hB : (Sel.partner p.1 p.2).1.2.1.isRight = true) :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    ∃ z ∈ swarmFullThickTorus4D,
      cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
        (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) (GN.glued p).sgnV1 z ∉ V.V_inj t := by
  dsimp only
  obtain ⟨z,hz,he⟩ := cdxUltra25B_wide_end_coincides_at_some_parameter GN p
  refine ⟨z,hz,?_⟩
  intro hWide
  obtain ⟨U,_,hFull,_,hOld⟩ := W.old.hS_dom_V p (GN.glued p).sgnV1
  have hOld' := hOld ⟨z,hFull hz,rfl⟩
  rw [hB] at hOld'
  have hneq := cdxUltra25B_wideA_ne_oldB (W.old.hp_params p) (GN.glued p).sgnV1 hz
  apply hneq
  have heq := he
  change (S1.t _).torusMap _ _ = (S1.t _).torusMap _ _ at heq
  rw [hB] at heq
  exact V.hVinj_inj _ hWide hOld' heq


/-- A fixed positive Voronoi margin can be chosen for each target
before looking at any glued neck. A B partner must use a shell radius
at least that margin. Thus the standard small-chart construction
cannot repair a B target by merely using the wide A end map. -/
theorem cdxUltra25B_wide_B_radius_lower_bound
    (GN : CdxUltra25WideGluedNeckAndOuterData W) :
    ∃ d : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ,
      (∀ t, 0 < d t) ∧
      ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = true →
        d (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) ≤ W.old.ε_s p := by
  choose d hd hsub using fun t : SwarmV5.SwarmStage1ParPunctureIdx S1 =>
    v0_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
      (V.hVinj_open t) (V.hMod_Vinj t)
  refine ⟨d,hd,?_⟩
  intro p hB
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  change d t ≤ W.old.ε_s p
  by_contra! hsmall
  obtain ⟨z,hz,hEscape⟩ := cdxUltra25B_wide_B_forces_coordinate_escape GN p hB
  let S := cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
    (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) (GN.glued p).sgnV1
  obtain ⟨δ,Φ,v,hδ,_,hv2,hEq⟩ := cdxUltra25_widePinchedA_repr (W.old.hp_params p)
    (GN.glued p).sgnV1 (W.tilt p) (s2b_fullThick_sub_openDom hz)
  let Θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_wideBumpedAngle δ v) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
  have hEq' : S z = torusThickMap Θ.1 Φ.1 v := hEq
  have hQ := cdxUltra25_wideBumpedAngle_exterior hδ Φ.1 v
  have hP : (Θ, Φ) ∈ torusPunctured2D := by
    change (1/16 : ℝ) ≤ _
    exact (show (1/16:ℝ) ≤ (7/16)^2 by norm_num).trans hQ.le
  obtain ⟨v₀,hv₀,hdist⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ) (φ := Φ)
    (v := v) (W.old.hp_params p).hεs0.le hv2.le
  apply hEscape
  change S z ∈ V.V_inj t
  apply hsub t
  rw [hEq']
  exact Metric.mem_thickening_iff.mpr
    ⟨torusThickMap Θ.1 Φ.1 v₀,
      ⟨((Θ,Φ),⟨v₀,mem_closedBall_zero_iff.mpr hv₀⟩),⟨hP,trivial⟩,rfl⟩,
      hdist.trans_lt hsmall⟩

end Actual

#print axioms cdxUltra25B_wideA_ne_oldB
#print axioms cdxUltra25B_wide_end_not_all_changed
#print axioms cdxUltra25B_wide_end_coincides_at_some_parameter
#print axioms cdxUltra25B_wide_B_forces_coordinate_escape
#print axioms cdxUltra25B_wide_B_radius_lower_bound
end Poincare4DModern.Core
