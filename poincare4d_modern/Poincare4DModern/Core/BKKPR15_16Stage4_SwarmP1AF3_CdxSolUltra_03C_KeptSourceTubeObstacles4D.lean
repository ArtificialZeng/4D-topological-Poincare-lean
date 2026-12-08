import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_14_KeptBaseFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_03_BodyInterfaceClearances4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02G1_AssignedDisjointExteriorTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01A_ActualSelectionWallGuard4D

/-! A closed pre-donor obstacle on the actual selected source family, with
base injection, both M1-core clearances, and clearance from ALL retained
bases. This is independent of donor offsets and does not assume a globally
finite branch set. All exterior annuli can avoid this entire obstacle
simultaneously. No claim of a framed seam to those annuli is made. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

private abbrev I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- Simultaneously thin the actual kept base on each branch, after selecting
the excised domains, but before choosing donor offsets. Its entire union
is a closed set disjoint from both M1 core families and from the retained
Stage-1 bases; only its actual attaching seams may meet Stage-1 bodies. -/
theorem cdxSolUltra_keptSource_closed_preDonorObstacle
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (Kdom : I (sep := sep) → Set ClosedD2)
    (hClosed : ∀ x, IsClosed (Kdom x))
    (hOff : ∀ x u, u ∈ Kdom x → u ∉ Sel.P x)
    (Zextra : I (sep := sep) → Set M)
    (hZextra : ∀ x, IsClosed (Zextra x))
    (hCoreExtra : ∀ x, Disjoint ((G.C x).disc.core '' Kdom x) (Zextra x))
    (hBdyExtra : ∀ x, Disjoint (range (s2bParBdry x).map) (Zextra x)) :
    ∃ C : ∀ x : I (sep := sep), SmoothCap4D (s2bParBdry x),
      let B (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kdom x}
      let O (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle |
        (p.1 : Euc2) ∈ OpenD2 ∧ p.1 ∈ Kdom x}
      (∀ x u, (C x).disc.core u = (G.C x).disc.core u) ∧
      (∀ x, range (C x).disc.framing ⊆ range (G.C x).disc.framing) ∧
      (∀ x, InjOn (C x).disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1 ∈ Kdom x})) ∧
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧ IsClosed (⋃ x, B x) ∧
      (∀ x, Disjoint (O x) (v6StepDKbB Qv)) ∧
      (∀ m, Disjoint (range (sep.M_A1 m).disc.core) (⋃ x, B x) ∧
        Disjoint (range (sep.M_B1 m).disc.core) (⋃ x, B x)) ∧
      (∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) (⋃ x, B x)) ∧
      (∀ x, Disjoint (B x) (Zextra x)) := by
  classical
  let J := I (sep := sep)
  obtain ⟨U,hU,ht⟩ := cdxUltra25_thin_kept_base_family (G := G) hFull probe hClear Sel hExt Kdom hClosed hOff
  choose R₁ ρ₁ hR₁0 hR₁1 hρ₁0 hρ₁1 hT using fun x : J => (ht x).2
  choose R₂ ρ₂ hR₂lo hR₂1 hρ₂0 hρ₂1 hE using fun x : J =>
    s2b_exists_thinNormal_disj_closed (G.C x) (hClosed x) (hZextra x) (hCoreExtra x) (hBdyExtra x)
  let R (x : J) := max (R₁ x) (R₂ x)
  let ρ (x : J) := min (ρ₁ x) (ρ₂ x)
  have hR0 (x : J) : 0 < R x := (hR₁0 x).trans_le (le_max_left _ _)
  have hR1 (x : J) : R x < 1 := max_lt (hR₁1 x) (hR₂1 x)
  have hρ0 (x : J) : 0 < ρ x := lt_min (hρ₁0 x) (hρ₂0 x)
  have hρ1 (x : J) : ρ x ≤ 1 := (min_le_left _ _).trans (hρ₁1 x)
  let C (x : J) := (G.C x).thinNormal (hρ0 x) (hρ1 x) (hR0 x) (hR1 x)
  let B (x : J) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kdom x}
  let O (x : J) := (C x).disc.framing '' {p : StandardHandle |
    (p.1 : Euc2) ∈ OpenD2 ∧ p.1 ∈ Kdom x}
  have hf := fun x : J => hT x (hρ0 x) (hρ1 x) (hR0 x) (hR1 x)
    (le_max_left _ _) (min_le_left _ _)
  have hExtra (x : J) : Disjoint (B x) (Zextra x) :=
    hE x (hρ0 x) (hρ1 x) (hR0 x) (hR1 x) (le_max_right _ _) (min_le_right _ _)
  have hBsub (x : J) : B x ⊆ range (G.C x).disc.framing :=
    (image_subset_range _ _).trans (hf x).1
  have hBLF : LocallyFinite B := G.lf.subset hBsub
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hBcompact (x : J) : IsCompact (B x) :=
    ((hClosed x).preimage continuous_fst).isCompact.image (C x).disc.framing.continuous
  refine ⟨C, fun x => (G.C x).thinNormal_core_eq (hρ0 x) (hρ1 x) (hR0 x) (hR1 x),
    fun x => (hf x).1, fun x => (hf x).2.1,
    fun x y hxy => (hU hxy).mono (hf x).2.2.1 (hf y).2.2.1,
    hBLF, hBLF.isClosed_iUnion (fun x => (hBcompact x).isClosed), ?_, ?_, ?_, hExtra⟩
  · intro x
    exact (hf x).2.2.2.2.1.mono_right (fun _ h =>
      Or.inl (Or.inr (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy h)))
  · intro m
    exact ⟨disjoint_iUnion_right.mpr fun x => ((hf x).2.2.2.2.2.2.1 m).symm,
      disjoint_iUnion_right.mpr fun x => (((hf x).2.2.2.2.2.1 m).mono_right subset_union_right).symm⟩
  · intro m
    apply disjoint_iUnion_right.mpr
    intro x
    by_cases h : m = x.1
    · subst m
      have hRet : S1.B.swarmRetainedBase S1.ρ x.1 ⊆ (S1.T x.1).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact subset_union_left
      rw [disjoint_left]
      rintro z hz ⟨p,hp,rfl⟩
      by_cases hopen : (p.1 : Euc2) ∈ OpenD2
      · exact disjoint_left.mp (hf x).2.2.2.1 ⟨p,⟨hopen,hp⟩,rfl⟩ (hRet hz)
      · have hn : ‖(p.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
            (le_of_not_gt fun hlt => hopen (mem_ball_zero_iff.mpr hlt))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hn⟩
        exact disjoint_left.mp (cdx25B_parBdry_disj_retBase (sep := sep) x)
          ⟨q,((C x).disc.agrees_boundary q).symm⟩ hz
    · exact ((hf x).2.2.2.2.2.2.2.2.mono_right
        (fun z hz => SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 (Ne.symm h)
          (by rw [S1.stage1_thickening_eq]; exact Or.inl hz))).symm

/-- Feed the fixed kept source obstacle into the simultaneous exterior
tube allocation. All tubes miss all kept source frames, even for
self-hits and across the countably many branches. Both endpoint core
circles and their common retained-base pole are recorded; no compatibility
of the full endpoint frames is inferred from these circle identities. -/
theorem cdxSolUltra_keptSource_disjoint_exterior_tubes
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (Kdom : I (sep := sep) → Set ClosedD2)
    (hClosed : ∀ x, IsClosed (Kdom x))
    (hOff : ∀ x u, u ∈ Kdom x → u ∉ Sel.P x)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (hw : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv))
    (θ : Bool × S2BPuncIdx Sel → BoundaryS1) :
    ∃ (C : ∀ x : I (sep := sep), SmoothCap4D (s2bParBdry x))
      (A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
      let B (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kdom x}
      let O (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle |
        (p.1 : Euc2) ∈ OpenD2 ∧ p.1 ∈ Kdom x}
      (∀ x u, (C x).disc.core u = (G.C x).disc.core u) ∧
      (∀ x, range (C x).disc.framing ⊆ range (G.C x).disc.framing) ∧
      (∀ x, InjOn (C x).disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1 ∈ Kdom x})) ∧
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧ IsClosed (⋃ x, B x) ∧
      (∀ x, Disjoint (O x) (v6StepDKbB Qv)) ∧
      (∀ m, Disjoint (range (sep.M_A1 m).disc.core) (⋃ x, B x) ∧
        Disjoint (range (sep.M_B1 m).disc.core) (⋃ x, B x)) ∧
      Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i => (A i).F '' cdx25B_annulus) ∧
      (∀ i b p, Disjoint ((A i).F '' cdx25B_annulus)
        ((((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)) ∧
      ∀ i : Bool × S2BPuncIdx Sel,
        let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        let k := idx.1
        ∃ (z : ClosedD2) (t ρ : ℝ),
          (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (z.1,0)) =
            ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
          1/4-1/1024 < t ∧ t < 1/4 ∧ 1 < ρ ∧ ρ < 9/8 ∧
          (∀ u : BoundaryS1, (A i).F (euc2ProdToEuc4 (u.1,0)) =
            (S1.t k).torusMap idx.2.1
              (torusChordMap (euc2ProdToEuc4 (t • (θ i).1,ρ • u.1)))) ∧
          (∀ u : BoundaryS1, (A i).F (euc2ProdToEuc4 ((3/2:ℝ) • u.1,0)) =
            (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (z.1,ρ • u.1))) ∧
          Disjoint ((A i).F '' cdx25B_annulus)
            (cdxAstraV3B_donorTubeObstacle sep ∪ (⋃ x, B x) ∪ ⋃ l, (S1.T l).stage.toThickened.thickening) ∧
          (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            ((A i).F '' cdx25B_annulus) := by
  obtain ⟨C,hCore,hSub,hInj,hPw,hLF,hZcl,hWall,hM1,hRet,_⟩ :=
    cdxSolUltra_keptSource_closed_preDonorObstacle (G := G) (Sel := Sel)
      hFull probe hClear hExt Kdom hClosed hOff (fun _ => ∅)
      (fun _ => isClosed_empty) (fun _ => disjoint_empty _) (fun _ => disjoint_empty _)
  obtain ⟨A,hApw,hAlf,hAD,hAT⟩ := cdxAstraV3B_assigned_disjoint_exterior_tubes R H hw θ hZcl hRet
  exact ⟨C,A,hCore,hSub,hInj,hPw,hLF,hZcl,hWall,hM1,hApw,hAlf,hAD,hAT⟩

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
/-- Grouping a locally finite family by its source index preserves local
finiteness. In particular the number of source branches need not be finite. -/
theorem cdxSolUltra_locallyFinite_groupBy {X : Type*} [TopologicalSpace X]
    {A B : Type*} {F : A → Set X} (hF : LocallyFinite F) (f : A → B) :
    LocallyFinite (fun b => ⋃ a : {a : A // f a = b}, F a.1) := by
  intro x
  obtain ⟨U,hU,hFin⟩ := hF x
  refine ⟨U,hU,(hFin.image f).subset ?_⟩
  rintro b ⟨z,hz,hzU⟩
  obtain ⟨⟨a,ha⟩,hzF⟩ := mem_iUnion.mp hz
  exact ⟨a,⟨z,hzF,hzU⟩,ha⟩

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
private theorem cdxSolUltra_lf_union {X : Type*} [TopologicalSpace X]
    {A : Type*} {F H : A → Set X} (hF : LocallyFinite F) (hH : LocallyFinite H) :
    LocallyFinite (fun a => F a ∪ H a) := by
  intro x
  obtain ⟨U,hU,hFinU⟩ := hF x
  obtain ⟨V,hV,hFinV⟩ := hH x
  refine ⟨U ∩ V,inter_mem hU hV,(hFinU.union hFinV).subset ?_⟩
  rintro a ⟨z,hz,hzU,hzV⟩
  exact hz.elim (fun h => Or.inl ⟨z,h,hzU⟩) (fun h => Or.inr ⟨z,h,hzV⟩)

/-- The global family of actually assembled compact Stage-2 bodies is
locally finite if each body is contained in the kept source, assigned
two-bank donor envelopes, and locally finite families of connecting
pieces, grouped by the original puncture source. Consequently the full
dynamic body obstacle and every foreign-body subfamily are closed.
This is not an assertion of disjointness of pieces or existence of the
geometric seams. -/
theorem cdxSolUltra_actualBodyEnvelope_closed
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (B : I (sep := sep) → Set M) (hB : LocallyFinite B)
    (T : Bool × S2BPuncIdx Sel → Set M) (hT : LocallyFinite T)
    (F : I (sep := sep) → Set M) (hF : ∀ x, IsCompact (F x))
    (hSub : ∀ x, F x ⊆ B x ∪
      (⋃ i : {i : Bool × S2BPuncIdx Sel // i.2.1 = x},
        ((R i.1.1).torus i.1.2).torusMap '' swarmFullThickTorus4D) ∪
      (⋃ i : {i : Bool × S2BPuncIdx Sel // i.2.1 = x}, T i.1)) :
    LocallyFinite F ∧ IsClosed (⋃ x, F x) ∧
      ∀ S : Set (I (sep := sep)), IsClosed (⋃ x : S, F x.1) := by
  let J := Bool × S2BPuncIdx Sel
  let W (i : J) := ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D
  have hW : LocallyFinite W := by
    intro x
    obtain ⟨U,hU,hFinU⟩ := (R false).properties.2.1 x
    obtain ⟨V,hV,hFinV⟩ := (R true).properties.2.1 x
    refine ⟨U ∩ V,inter_mem hU hV,
      (((finite_singleton false).prod hFinU).union ((finite_singleton true).prod hFinV)).subset ?_⟩
    rintro ⟨b,p⟩ ⟨z,hz,hzU,hzV⟩
    cases b
    · exact Or.inl ⟨rfl,⟨z,hz,hzU⟩⟩
    · exact Or.inr ⟨rfl,⟨z,hz,hzV⟩⟩
  let f (i : J) : I (sep := sep) := i.2.1
  have hLF := ((cdxSolUltra_lf_union
    (cdxSolUltra_lf_union hB (cdxSolUltra_locallyFinite_groupBy hW f))
    (cdxSolUltra_locallyFinite_groupBy hT f))).subset hSub
  exact ⟨hLF,hLF.isClosed_iUnion (fun x => (hF x).isClosed),fun S =>
    (hLF.comp_injective (Subtype.val_injective (p := fun x => x ∈ S))).isClosed_iUnion
      (fun x => (hF x.1).isClosed)⟩

#print axioms cdxSolUltra_keptSource_closed_preDonorObstacle
#print axioms cdxSolUltra_keptSource_disjoint_exterior_tubes
#print axioms cdxSolUltra_locallyFinite_groupBy
#print axioms cdxSolUltra_actualBodyEnvelope_closed
end Poincare4DModern.Core
