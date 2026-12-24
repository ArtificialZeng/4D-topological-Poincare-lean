import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_DescentReserve4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! At the actual selected puncture reserve the full compact descent
to the common gap, up to the lower radial face of its shell. The
radius budget is selected before the wide plan; this reserve is
independent of the much later positive exit width. Only the obstacle
field W.Z changes; the complete old shell plan and its maps are fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}

/-- Exact reserved compact band independent of the chosen later exit
width. The reserve may include the lower face of the current shell;
the shortened exit will use its strict radial sub-band instead. -/
def cdxUltra25_selectedDescentReserve
    (W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B)
    (p : S2BPuncIdx Sel) (τ_m : ℝ) : Set M :=
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let μ := W.old.ε_min_tor t
  (S1.t t.1).torusMap t.2.1 ''
    (cdxUltra25_radialTaperTwist (Real.pi/2+1/8) (1+μ/4) (1+μ/2) ''
      cdxUltra25_radialDescentBand (W.old.τ_star p) (W.old.φ_star p) (τ_m/64)
        (1+μ/4) (1+W.old.ε_s p-W.old.ε_t0 p))

/-- Construct an actual enlarged W.Z on the selected torus, not an
independent cap or body factory. Every subsequently glued neck must
clear that very reserve. -/
theorem cdxUltra25_exists_selected_descent_reserved_plan
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {τ_m : ℝ} (hτm : 0 < τ_m) (hτmhi : τ_m ≤ 1/64) :
    ∃ lim : ℝ, 0 < lim ∧
      ∀ (W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B)
        (p : S2BPuncIdx Sel),
        s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t →
        (3/4 : ℝ)*τ_m ≤ W.old.τ_star p →
        |W.old.τ_star p| ≤ 1/32 → |W.old.φ_star p| ≤ 1/64 →
        W.old.ε_s p < lim →
        ∃ W' : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B,
          W'.old = W.old ∧ W'.Z = W.Z ∪ cdxUltra25_selectedDescentReserve W p τ_m ∧
          IsCompact (cdxUltra25_selectedDescentReserve W p τ_m) ∧
          Disjoint (cdxUltra25_selectedDescentReserve W p τ_m)
            (cdxUltra25_genericCoreSeamUnion G) ∧
          Disjoint (cdxUltra25_selectedDescentReserve W p τ_m)
            (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
          Disjoint (cdxUltra25_selectedDescentReserve W p τ_m)
            (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
          HasControlDiameter r η_tor (cdxUltra25_selectedDescentReserve W p τ_m) ∧
          ∀ (GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W'),
            Disjoint (cdxUltra25_selectedDescentReserve W p τ_m) (⋃ q, (GN.glued q).K_neck) := by
  obtain ⟨lim,hlim,hR⟩ := cdxUltra25_exists_descent_reserve_margin G hFull hCr hClear V t
    (thetaMin := τ_m/2) (half_pos hτm) (by linarith)
  refine ⟨lim,hlim,?_⟩
  intro W p ht hτlo hτhi hφ hs
  let μ := W.old.ε_min_tor t
  let a := 1+μ/4
  let hi := 1+μ/2
  let b := 1+W.old.ε_s p-W.old.ε_t0 p
  have hμ : 0 < μ := W.old.hεmin_pos t
  have ha : 1 < a := by dsimp [a]; linarith
  have hb : b ≤ 1+2*W.old.ε_s p := by
    dsimp [b]
    linarith [(W.old.hp_params p).hεs0,(W.old.hp_params p).hεt0_pos]
  have hlow : τ_m/2 ≤ W.old.τ_star p-τ_m/64 := by linarith
  have hhigh : |W.old.τ_star p|+τ_m/64 ≤ 1/16 := by linarith
  have hpHi : |W.old.φ_star p|+τ_m/64 ≤ 1/8 := by linarith
  have hApos : 0 ≤ a := by linarith
  have hath : a < hi := by dsimp [a,hi]; linarith
  obtain ⟨_,_,hCpt,hCore,hFixed,hStage,hSmall⟩ :=
    hR (τ:=W.old.τ_star p) (φ:=W.old.φ_star p) (δ:=τ_m/64) (a:=a)
      (b:=b) (lo:=a) (hi:=hi) (e:=W.old.ε_s p)
      hlow hhigh hpHi ha le_rfl hApos hath hb (W.old.hp_params p).hεs0.le hs
  let L := cdxUltra25_selectedDescentReserve W p τ_m
  have hEq : L =
    (S1.t t.1).torusMap t.2.1 ''
      (cdxUltra25_radialTaperTwist (Real.pi/2+1/8) a hi ''
        cdxUltra25_radialDescentBand (W.old.τ_star p) (W.old.φ_star p) (τ_m/64) a b) := by
    unfold L cdxUltra25_selectedDescentReserve
    rw [ht]
  rw [←hEq] at hCpt hCore hFixed hStage hSmall
  let W' : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B := {
    W with
    Z := W.Z ∪ L
    hZclosed := W.hZclosed.union hCpt.isClosed
    hZclear := W.hZclear.union_left hCore
    band_sub := fun p => (W.band_sub p).trans subset_union_left
    changed := fun p s z hz h => Or.inl (W.changed p s z hz h) }
  exact ⟨W',rfl,rfl,hCpt,hCore,hFixed,hStage,hSmall,fun GN =>
    disjoint_iUnion_right.mpr fun q => ((GN.hKneck_disj_highBand q).symm.mono_left subset_union_right)⟩

#print axioms cdxUltra25_exists_selected_descent_reserved_plan
end Poincare4DModern.Core
