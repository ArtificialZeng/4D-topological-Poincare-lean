import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_19_HighBandCoreClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A locally finite family of compact enlarged high-normal bands is chosen in
the actual Stage-1 charts. Unlike clearance merely from the core/seam union,
normal thinning then frees the entire full generic cap framing from every
one of these neighborhoods, preserving its original attaching region.
This addresses the changed part of the wide Case-A angular twist but does
not assert that an arbitrary Case-B shell or the relative gluing exists.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Function Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {η_cap η_pre2 η_sep : ControlRadius}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  (G : Extra05EGenericCapFamily
    (extra05E_sub25_parBdry (S1:=S1) (hG_eq:=sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))

/-- Simultaneous choice of closed high-band neighborhoods whose union is
closed and misses every generic core and full attaching seam. Thus no
uniform-in-index lower bound on normal radii is needed. -/
theorem cdxUltra25_highBand_closed_neighborhood_family :
    ∃ a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ,
      (∀ t, 0 < a t) ∧
      (∀ t, Metric.cthickening (a t) cdxUltra25_highBandTorus ⊆
        (S1.t t.1).torusOpenDom t.2.1) ∧
      let Z (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M :=
        (S1.t t.1).torusMap t.2.1 '' Metric.cthickening (a t) cdxUltra25_highBandTorus
      (∀ t, IsCompact (Z t)) ∧ LocallyFinite Z ∧
      IsClosed (⋃ t, Z t) ∧ Disjoint (⋃ t, Z t) (cdxUltra25_genericCoreSeamUnion G) := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  let Tor (t : T) : Set M := (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D
  have hTor_lf : LocallyFinite Tor := by
    intro x
    obtain ⟨U,hUx,hUfin⟩ := s2b_stage1_thickening_lf S1 x
    let Fib (k : Qv.Q.S.κ) : Set T :=
      Set.range (fun p : {j : Fin (S1.C k).g // S1.isParTorus k j} => (⟨k,p⟩ : T))
    have hFin (k : Qv.Q.S.κ) : (Fib k).Finite := Set.finite_range _
    refine ⟨U,hUx,(hUfin.biUnion (t := Fib) (fun k _ => hFin k)).subset ?_⟩
    rintro t ⟨y,hy,hU⟩
    have htU : t.1 ∈ {i | ((S1.T i).stage.toThickened.thickening ∩ U).Nonempty} :=
      ⟨y, S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1,hy⟩), hU⟩
    exact mem_biUnion htU (show t ∈ Fib t.1 from ⟨t.2,by cases t; rfl⟩)
  obtain ⟨W,hWopen,hWsub,hWlf⟩ := exists_locallyFinite_open_expansion Tor hTor_lf
  let V (t : T) : Set Euc4 := (S1.t t.1).torusOpenDom t.2.1 ∩
    (S1.t t.1).torusMap t.2.1 ⁻¹' (W t ∩ (cdxUltra25_genericCoreSeamUnion G)ᶜ)
  have hVopen (t : T) : IsOpen (V t) :=
    ((S1.t t.1).htor_cd t.2.1).continuousOn.isOpen_inter_preimage
      ((S1.t t.1).htor_open t.2.1)
      ((hWopen t).inter (cdxUltra25_genericCoreSeamUnion_closed G).isOpen_compl)
  have hVsub (t : T) : cdxUltra25_highBandTorus ⊆ V t := by
    intro z hz
    exact ⟨(S1.t t.1).htor_dom t.2.1 hz.1.1,
      hWsub t ⟨z,hz.1.1,rfl⟩,
      fun hc => Set.disjoint_left.mp (cdxUltra25_highBand_disj_genericCoreSeamUnion G t.1 t.2.1)
        ⟨z,hz,rfl⟩ hc⟩
  have hex (t : T) := cdxUltra25_highBandTorus_isCompact.exists_thickening_subset_open
    (hVopen t) (hVsub t)
  choose b hb hthick using hex
  let a (t : T) := b t / 2
  have ha (t : T) : 0 < a t := half_pos (hb t)
  have hct (t : T) : Metric.cthickening (a t) cdxUltra25_highBandTorus ⊆ V t :=
    (Metric.cthickening_subset_thickening' (hb t) (half_lt_self (hb t)) _).trans (hthick t)
  have hdom (t : T) : Metric.cthickening (a t) cdxUltra25_highBandTorus ⊆
      (S1.t t.1).torusOpenDom t.2.1 := (hct t).trans inter_subset_left
  let Z (t : T) : Set M := (S1.t t.1).torusMap t.2.1 '' Metric.cthickening (a t) cdxUltra25_highBandTorus
  have hZc (t : T) : IsCompact (Z t) :=
    cdxUltra25_highBandTorus_isCompact.cthickening.image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (hdom t))
  have hZlf : LocallyFinite Z := hWlf.subset fun t => by
    rintro _ ⟨z,hz,rfl⟩
    exact (hct t hz).2.1
  refine ⟨a,ha,hdom,hZc,hZlf,hZlf.isClosed_iUnion (fun t => (hZc t).isClosed),?_⟩
  rw [Set.disjoint_left]
  rintro _ hz hCore
  obtain ⟨t,ht⟩ := mem_iUnion.mp hz
  obtain ⟨z,hz',rfl⟩ := ht
  exact (hct t hz').2.2 hCore

/-- All generic cap framings, including their unmodified full attaching
regions, can be thinned simultaneously off the same enlarged high-band
union. The statement permits arbitrary independent further thinning within
the selected thresholds. -/
theorem cdxUltra25_highBand_thin_all_generic_framings :
    ∃ a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ,
      (∀ t, 0 < a t) ∧
      (∀ t, Metric.cthickening (a t) cdxUltra25_highBandTorus ⊆
        (S1.t t.1).torusOpenDom t.2.1) ∧
      let Z := ⋃ t : SwarmV5.SwarmStage1ParPunctureIdx S1,
        (S1.t t.1).torusMap t.2.1 '' Metric.cthickening (a t) cdxUltra25_highBandTorus
      IsClosed Z ∧
      ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        ∃ (Rmin ρmax : ℝ), 0 < Rmin ∧ Rmin < 1 ∧ 0 < ρmax ∧ ρmax ≤ 1 ∧
        ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
          Rmin ≤ r₀ → ρ' ≤ ρmax →
          Disjoint (Set.range ((G.C x).thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing) Z := by
  obtain ⟨a,ha,hdom,_,_,hZclosed,hZclear⟩ := cdxUltra25_highBand_closed_neighborhood_family G
  refine ⟨a,ha,hdom,hZclosed,?_⟩
  intro x
  let Z : Set M := ⋃ t : SwarmV5.SwarmStage1ParPunctureIdx S1,
    (S1.t t.1).torusMap t.2.1 '' Metric.cthickening (a t) cdxUltra25_highBandTorus
  have hCore : Disjoint ((G.C x).disc.core '' (Set.univ : Set ClosedD2)) Z :=
    hZclear.symm.mono_left fun p hp => mem_iUnion.mpr ⟨x,Or.inl (Set.image_subset_range _ _ hp)⟩
  have hBdy : Disjoint (Set.range (extra05E_sub25_parBdry x).map) Z :=
    hZclear.symm.mono_left fun p hp => mem_iUnion.mpr ⟨x,Or.inr hp⟩
  obtain ⟨b,c,hb,hb1,hc,hc1,hThin⟩ :=
    s2b_exists_thinNormal_disj_closed (G.C x) isClosed_univ hZclosed hCore hBdy
  refine ⟨b,c,by linarith,hb1,hc,hc1,?_⟩
  intro ρ' r₀ hρ'0 hρ'1 hr0 hr1 hR hρ
  simpa only [Set.mem_univ,Set.ofPred_true,Set.image_univ] using
    hThin hρ'0 hρ'1 hr0 hr1 hR hρ

/-- A changed high-normal coordinate with small radial enlargement is in
the compact coordinate collar used above. This form can be combined with
the actual wide angular-twist representation. -/
theorem cdxUltra25_highBand_expanded_mem_cthickening
    (θ φ : BoundaryS1) (v : Euc 2) {e a : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1/64) (hea : e ≤ a)
    (hQ : (7/16 : ℝ)^2 ≤ ‖θ.1-torusBaseE0‖^2 + ‖φ.1-torusBaseE0‖^2)
    (hv : ‖v‖ ≤ 1 + 2*e) (hHigh : 15/32 < |v 1|) :
    torusThickMap θ.1 φ.1 v ∈ Metric.cthickening a cdxUltra25_highBandTorus := by
  obtain ⟨v₀,hv₀,hd⟩ := r2b_torusThickMap_dist_v_proj (θ:=θ) (φ:=φ) he hv
  let d := v-v₀
  have heq : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀ =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * d 0) • θ.1, ((1 / 4 : ℝ) * d 1) • φ.1) := by
    ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4,d] <;> ring
  have hsq : ‖torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀‖ ^ 2 =
      ‖((1/4 : ℝ)*d 0) • θ.1‖ ^ 2 + ‖((1/4 : ℝ)*d 1) • φ.1‖ ^ 2 := by
    rw [heq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four,Fin.sum_univ_two,Fin.sum_univ_two]
    simp [euc2ProdToEuc4,Real.norm_eq_abs]; ring
  have hnorm : ‖((1/4 : ℝ)*d 1) • φ.1‖ = (1/4)*|d 1| := by
    rw [norm_smul,norm_eq_one_of_boundaryS1,mul_one,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  rw [hnorm,←dist_eq_norm] at hsq
  have hle : (1/4)*|d 1| ≤ dist (torusThickMap θ.1 φ.1 v) (torusThickMap θ.1 φ.1 v₀) := by
    nlinarith [sq_nonneg ‖((1/4 : ℝ)*d 0) • θ.1‖, abs_nonneg (d 1),
      dist_nonneg (x:=torusThickMap θ.1 φ.1 v) (y:=torusThickMap θ.1 φ.1 v₀)]
  have hd1 : |v 1 - v₀ 1| ≤ 4*e := by
    change |d 1| ≤ 4*e
    linarith
  have hHigh' : (1/4 : ℝ) ≤ |v₀ 1| := by
    have htri : |v 1| ≤ |v 1-v₀ 1| + |v₀ 1| := by
      simpa only [sub_add_cancel] using abs_add_le (v 1-v₀ 1) (v₀ 1)
    linarith
  have hmem : torusThickMap θ.1 φ.1 v₀ ∈ cdxUltra25_highBandTorus := by
    refine ⟨cdxUltra25_thickMap_mem_exposedTorus θ φ ⟨v₀,mem_closedBall_zero_iff.mpr hv₀⟩ hQ,?_⟩
    change (1/4 : ℝ) ≤ |torusThickInvV (torusThickMap θ.1 φ.1 v₀) 1|
    rw [(torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hv₀).2.2]
    exact hHigh'
  exact Metric.mem_cthickening_of_dist_le _ _ a _ hmem (hd.trans hea)

#print axioms cdxUltra25_highBand_expanded_mem_cthickening
#print axioms cdxUltra25_highBand_closed_neighborhood_family
#print axioms cdxUltra25_highBand_thin_all_generic_framings

end Poincare4DModern.Core
