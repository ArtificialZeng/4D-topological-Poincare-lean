import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_06_MeridianProjectionObstruction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_03A1_WindingAndAngleLift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Shape-independent test for an initial-boundary linking obstruction

The actual generic cap family for Sub2.5 already supplies a continuous
disk for every initial parallel attaching core. Its open image avoids
the complete open and core obstacle union, not merely a thin B wall.
This disk need not be embedded, so it does not furnish the required
Stage-2 body. It does, however, exclude a nontrivial boundary winding
in the relative complement of these fixed obstacles.

A bridge disk in the union of full B wall and exact dual core cannot
meet the open body of any V3 witness, irrespective of shell geometry.
A proof that such a bridge must meet an arbitrary candidate therefore
requires extra topology, beyond its existence as a continuous disk.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section RelativeDisk

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- The one-dimensional attaching core, with normal coordinate zero. -/
def cdxUltra25_attachCore (b : FramedDiskBoundary M K) (u : BoundaryS1) : M :=
  b.map ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩

/-- The allowed relative complement: the fixed forbidden set (Z)
with the necessary one-dimensional attaching core exempted. -/
def cdxUltra25_relativeCoreComplement (b : FramedDiskBoundary M K) (Z : Set M) : Set M :=
  (Z \ Set.range (cdxUltra25_attachCore b))ᶜ

/-- Any cap whose open core avoids (Z) fills its attaching core in
this precise relative complement. Immersed disks are sufficient for
the claim, independent of any candidate punctured-torus parametrization. -/
theorem cdxUltra25_cap_fills_relativeCoreComplement
    {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {Z : Set M}
    (hclear : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C.disc.core u ∉ Z) :
    ∃ D : ClosedD2 → cdxUltra25_relativeCoreComplement b Z,
      Continuous D ∧ (∀ u, (D u).1 = C.disc.core u) ∧
      ∀ u : BoundaryS1, (D (boundaryS1ToD2 u)).1 = cdxUltra25_attachCore b u := by
  have hDmem (u : ClosedD2) :
      C.disc.core u ∈ cdxUltra25_relativeCoreComplement b Z := by
    intro hu
    by_cases hopen : (u : Euc 2) ∈ OpenD2
    · exact hclear u hopen hu.1
    · have hn : ‖(u : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
      let w : BoundaryS1 := ⟨u.1, mem_sphere_zero_iff_norm.mpr hn⟩
      have hw : boundaryS1ToD2 w = u := Subtype.ext rfl
      exact hu.2 ⟨w, by
        rw [← hw, C.disc.core_agrees_boundary]
        rfl⟩
  refine ⟨fun u => ⟨C.disc.core u, hDmem u⟩,
    C.disc.core.continuous.subtype_mk _, fun _ => rfl, ?_⟩
  intro u
  exact C.disc.core_agrees_boundary u

/-- No nonvanishing degree-one projection exists even on the relative
complement itself (no global map on the ambient manifold is needed). -/
theorem cdxUltra25_cap_excludes_relative_degree_one
    {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {Z : Set M}
    (hclear : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C.disc.core u ∉ Z)
    (L : cdxUltra25_relativeCoreComplement b Z → Euc 2)
    (hL : Continuous L)
    (hboundary : ∀ (u : BoundaryS1)
      (q : cdxUltra25_relativeCoreComplement b Z),
      q.1 = cdxUltra25_attachCore b u → L q = u.1) :
    ∃ q : cdxUltra25_relativeCoreComplement b Z, L q = 0 := by
  obtain ⟨D, hD, _, hbdry⟩ := cdxUltra25_cap_fills_relativeCoreComplement C hclear
  obtain ⟨u, hu⟩ := cdx25B_disk_extension_hits_zero (L ∘ D) (hL.comp hD)
    (fun w => hboundary w _ (hbdry w))
  exact ⟨D u, hu⟩

/-- Nonzero two-slit winding is likewise impossible for a continuous
nonvanishing function on this relative complement. The parametrization
of the attaching circle may be arbitrary. -/
theorem cdxUltra25_cap_excludes_relative_twoSlit
    {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {Z : Set M}
    (hclear : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C.disc.core u ∉ Z)
    (L : cdxUltra25_relativeCoreComplement b Z → ℂ)
    (hL : Continuous L) (hL_ne : ∀ q, L q ≠ 0)
    (h : ℝ → BoundaryS1) (hh_cont : ContinuousOn h (Icc 0 1)) (hh_per : h 0 = h 1)
    (γ : ℝ → ℂ)
    (hγ : ∀ t (q : cdxUltra25_relativeCoreComplement b Z),
      q.1 = cdxUltra25_attachCore b (h t) → γ t = L q)
    (hFirst : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 < (γ t).re)
    (hSecond : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ¬ (0 ≤ (γ t).re ∧ (γ t).im = 0))
    (h0_im : (γ 0).im < 0) (hHalf_im : 0 < (γ (1 / 2)).im) :
    False := by
  obtain ⟨D, hD, _, hbdry⟩ := cdxUltra25_cap_fills_relativeCoreComplement C hclear
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hcl_mem (s : ℝ) : cl s ∈ Icc 0 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let conePt : ℝ × ℝ → ClosedD2 := fun p =>
    ⟨cl p.1 • (h p.2 : Euc 2), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hcl_mem p.1).1, mem_sphere_zero_iff_norm.mp (h p.2).2, mul_one]
      exact (hcl_mem p.1).2)⟩
  let H : ℝ × ℝ → ℂ := fun p => L (D (conePt p))
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hval_cont : ContinuousOn (fun p : ℝ × ℝ => (conePt p : Euc 2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (hcl_c.comp continuous_fst).continuousOn.smul
        (continuous_subtype_val.comp_continuousOn (hh_cont.comp continuousOn_snd fun _ hp => (by exact hp.2)))
    have hmap : ContinuousOn conePt (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun p hp =>
      tendsto_subtype_rng.mpr (hval_cont p hp)
    exact (hL.comp hD).comp_continuousOn hmap
  have hH_top (t : ℝ) : H (1, t) = γ t := by
    have hpt : conePt (1, t) = boundaryS1ToD2 (h t) := by ext; simp [conePt, cl, boundaryS1ToD2]
    dsimp only [H]
    rw [hpt]
    exact (hγ t _ (hbdry (h t))).symm
  exact SwarmV5Close.v5c_not_nullhomotopic_two_slit_loop H hH_cont
    (fun s _ t _ => hL_ne (D (conePt (s,t))))
    (fun s _ => by dsimp only [H, conePt]; simp [hh_per])
    (fun t _ => by dsimp only [H, conePt]; congr 1; ext; simp [cl])
    (fun t ht => by rw [hH_top]; exact hFirst t ht)
    (fun t ht => by rw [hH_top]; exact hSecond t ht)
    (by rw [hH_top]; exact h0_im) (by rw [hH_top]; exact hHalf_im)

end RelativeDisk

section Sub25Exact

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_branch η_r1 η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}

/-- The literal Sub2.5 initial caps fill in the relative complement of
all Stage-1 bodies, full A/B attaching walls, fixed exact neck/slab,
crescent, MA1 cores, MB1 exact dual cores, and external Stage-1
obstacles, as encoded in the existing two obstacle sets. -/
theorem cdxUltra25_initialCore_fills_full_relative_complement
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ∃ D : ClosedD2 → cdxUltra25_relativeCoreComplement (extra05E_sub25_parBdry x)
      (extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x),
      Continuous D ∧ (∀ u, (D u).1 = (G.C x).disc.core u) ∧
      ∀ u : BoundaryS1, (D (boundaryS1ToD2 u)).1 = cdxUltra25_attachCore
        (extra05E_sub25_parBdry x) u := by
  refine cdxUltra25_cap_fills_relativeCoreComplement (G.C x) ?_
  intro u hu h
  rcases h with h | h
  · exact G.open_disj x u hu h
  · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ h


/-- The same relative disk already lies within the separated initial
cap's strict control-radius budget. Thus the absence of a boundary
winding obstruction does not rely on going arbitrarily far away. -/
theorem cdxUltra25_initialCore_controlled_relative_disk
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ∃ D : ClosedD2 → cdxUltra25_relativeCoreComplement (extra05E_sub25_parBdry x)
      (extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x),
      Continuous D ∧
      HasControlDiameter r η_sep (Set.range fun u => (D u).1) ∧
      (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 →
        (D u).1 ∉ extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x) ∧
      ∀ u : BoundaryS1, (D (boundaryS1ToD2 u)).1 = cdxUltra25_attachCore
        (extra05E_sub25_parBdry x) u := by
  obtain ⟨D, hD, hEq, hbdry⟩ := cdxUltra25_initialCore_fills_full_relative_complement G x
  have hsmall : HasControlDiameter r η_sep (Set.range (extra05E_sub25_initCap sep x).disc.framing) := by
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · exact (sep.hCpar_small k j h).1
    · exact (sep.hCpar_small k j h).2
  refine ⟨D, hD, hsmall.mono ?_, ?_, hbdry⟩
  · rintro _ ⟨u, rfl⟩
    change (D u).1 ∈ Set.range (extra05E_sub25_initCap sep x).disc.framing
    rw [hEq]
    exact G.sub x ((G.C x).disc.range_core_subset ⟨u, rfl⟩)
  · intro u hu h
    rw [hEq] at h
    rcases h with h | h
    · exact G.open_disj x u hu h
    · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ h

/-- In the exact relative complement relevant to the initial branch
attachment, a continuous degree-one map must vanish. Hence the existence
of a continuous nonvanishing winding separator of this type cannot be
deduced from the actual Sub2.5 hypotheses. -/
theorem cdxUltra25_initialCore_excludes_relative_degree_one
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (L : cdxUltra25_relativeCoreComplement (extra05E_sub25_parBdry x)
      (extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x) → Euc 2)
    (hL : Continuous L)
    (hboundary : ∀ (u : BoundaryS1)
      (q : cdxUltra25_relativeCoreComplement (extra05E_sub25_parBdry x)
        (extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x)),
      q.1 = cdxUltra25_attachCore (extra05E_sub25_parBdry x) u → L q = u.1) :
    ∃ q, L q = 0 := by
  refine cdxUltra25_cap_excludes_relative_degree_one (G.C x) ?_ L hL hboundary
  intro u hu h
  rcases h with h | h
  · exact G.open_disj x u hu h
  · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ h


/-- The actual Sub2.5 branch input excludes two-slit linking in the
full relative obstacle complement as well. -/
theorem cdxUltra25_initialCore_excludes_relative_twoSlit
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (L : cdxUltra25_relativeCoreComplement (extra05E_sub25_parBdry x)
      (extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x) → ℂ)
    (hL : Continuous L) (hL_ne : ∀ q, L q ≠ 0)
    (h : ℝ → BoundaryS1) (hh_cont : ContinuousOn h (Icc 0 1)) (hh_per : h 0 = h 1)
    (γ : ℝ → ℂ)
    (hγ : ∀ t (q : cdxUltra25_relativeCoreComplement (extra05E_sub25_parBdry x)
        (extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x)),
      q.1 = cdxUltra25_attachCore (extra05E_sub25_parBdry x) (h t) → γ t = L q)
    (hFirst : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 < (γ t).re)
    (hSecond : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ¬ (0 ≤ (γ t).re ∧ (γ t).im = 0))
    (h0_im : (γ 0).im < 0) (hHalf_im : 0 < (γ (1 / 2)).im) :
    False := by
  refine cdxUltra25_cap_excludes_relative_twoSlit (G.C x) ?_ L hL hL_ne h hh_cont hh_per γ hγ
    hFirst hSecond h0_im hHalf_im
  intro u hu hmem
  rcases hmem with hmem | hmem
  · exact G.open_disj x u hu hmem
  · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ hmem


/-- Every abstract bridge carrier in the union of full B wall and the
B-core of a V3 witness is disjoint from every open Stage-2 body, regardless
of the choice of shell, embedding or parametrization. -/
theorem cdxUltra25_v3_openBodies_clear_bridge
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2)
    (m l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
    (D : Set M)
    (hD : D ⊆ Set.range (W.toV2.M_B m).disc.core ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) :
    Disjoint ((S2.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map) D ∧
    Disjoint ((S2.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map) D := by
  have hcore : Set.range (W.toV2.M_B m).disc.core ⊆
      SwarmV5.swarmRound2ExactDualCore Qv m (W.toV2.M_B m) := subset_union_right
  refine ⟨?_, ?_⟩
  · exact (((W.toV2.hS2Body_clear_exact m l j).1.mono Set.sdiff_subset hcore).union_right
      (W.hGA_openBody_clear_bB l j m)).mono_right hD
  · exact (((W.toV2.hS2Body_clear_exact m l j).2.mono Set.sdiff_subset hcore).union_right
      (W.hGB_openBody_clear_bB l j m)).mono_right hD

end Sub25Exact

#print axioms cdxUltra25_cap_fills_relativeCoreComplement
#print axioms cdxUltra25_cap_excludes_relative_degree_one
#print axioms cdxUltra25_cap_excludes_relative_twoSlit
#print axioms cdxUltra25_initialCore_fills_full_relative_complement
#print axioms cdxUltra25_initialCore_controlled_relative_disk
#print axioms cdxUltra25_initialCore_excludes_relative_degree_one
#print axioms cdxUltra25_initialCore_excludes_relative_twoSlit
#print axioms cdxUltra25_v3_openBodies_clear_bridge

end Poincare4DModern.Core
