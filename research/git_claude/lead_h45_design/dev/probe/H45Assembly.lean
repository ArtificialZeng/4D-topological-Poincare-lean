import H45Target

/-!
# §10 H4 and H5 — assembly reductions and compiled findings (LEAD-CL-H45-DESIGN)

Original theorem INCOMPLETE. Elementary statements only: nothing here threads a handle,
builds a tube or performs a Whitney trick.

* H4: `threading_of_supplied`, `TowerTube.returned`, `requestTarget_of`, `h4_assembly`,
  `H4Output.portH4`, `H4Output.portRequest`.
* H5: `bsupport_of_R2`, `BSide.ofOneMove`, `BSide.toOneMove`, `h5_assembly`,
  `h45_of_h4_h5`, `H5Output.toPort` (CONDITIONAL on three side conditions of the
  unedited port record), `toPort_movedDescending`, `toPort_movedAscending`,
  `toPort_removed`, `toPort_added`, `H5Output.portH5`.
* Findings: `whitney_point_in_support`, `legacy_point_on_track`,
  `oneMove_point_on_track_or_casson`, `formula_eq_motionOf`, `two_tricks_rejected`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H45
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Poincare4D.H3
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-! ## H4, one request -/
section Request
variable {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q : LevelTree}
  {ρ : ThreadingRequestR3 R S₀ S₁ Q}

/-- The supplier form of H4a gives H4a: no new choice, the same placement. -/
theorem threading_of_supplied (h : suppliedThreadingTarget ρ) : threadingTarget ρ := by
  obtain ⟨I, ⟨s⟩⟩ := h
  exact ⟨⟨I, s⟩⟩

/-- The chosen chart of a threaded request is the contract's formula. -/
theorem Threaded.chosen_open (θ : Threaded ρ) (z : ThreadingContract.OpenHandle Q) :
    θ.chosen.openChart z = ρ.sourceFrame.framed.tower.e
      ((placementOf θ.input).intoTower (θ.standard.e.symm z)) := rfl

/-- A chosen handle lies in its tower, also as a compact handle. -/
theorem compact_in_tower
    (C : ThreadingContract.ChosenHandle ρ.sourceFrame.framed ρ.radius ρ.radius_ok) :
    range C.compactChart ⊆ range ρ.sourceFrame.framed.tower.e := by
  rintro _ ⟨z, rfl⟩
  rw [C.restrict_eq]
  exact C.in_tower (mem_range_self _)

/-- H4b ⇒ return, for EVERY chosen handle of the request: a tower tube returns the
handle with the exact target frame. The tube does not depend on the handle. -/
def TowerTube.returned (τ : TowerTube ρ)
    (C : ThreadingContract.ChosenHandle ρ.sourceFrame.framed ρ.radius ρ.radius_ok) :
    ThreadingContract.ReturnedHandle ρ.sourceFrame ρ.targetFrame C τ.tube :=
  have hc : range C.compactChart ⊆ τ.tube.source := (compact_in_tower C).trans τ.covers
  have hcont : Continuous fun z : ThreadingContract.CompactHandle Q ρ.radius =>
      (τ.tube.terminal ⟨C.compactChart z, hc (mem_range_self z)⟩).val :=
    continuous_subtype_val.comp (τ.tube.terminal.continuous.comp
      (C.compactChart.continuous.subtype_mk _))
  { contained := hc
    chart := ⟨_, hcont⟩
    embedding := hcont.isClosedEmbedding (fun z z' h =>
      C.compact_embedding.injective
        (congrArg Subtype.val (τ.tube.terminal.injective (Subtype.ext h))))
    transport_eq := fun _ => rfl
    in_original_tower := by
      rintro _ ⟨z, rfl⟩
      exact τ.tower_in _ (compact_in_tower C (mem_range_self z))
    exact_return_frame := fun z hz => by
      have e : C.compactChart z = ρ.sourceFrame.framed.frame
          ⟨ThreadingContract.compactInOpen Q ρ.radius ρ.radius_ok.2 z,
            lt_of_le_of_lt τ.cut_le hz⟩ := by
        rw [C.restrict_eq]
        exact C.exact_frame ⟨_, lt_of_le_of_lt τ.cut_le hz⟩
      have hx : ρ.sourceFrame.framed.frame
          ⟨ThreadingContract.compactInOpen Q ρ.radius ρ.radius_ok.2 z,
            lt_of_le_of_lt τ.cut_le hz⟩ ∈ τ.tube.source := e ▸ hc (mem_range_self z)
      have h := τ.frame_eq ⟨ThreadingContract.compactInOpen Q ρ.radius ρ.radius_ok.2 z, hz⟩ hx
      rw [← h]
      exact congrArg (fun x => (τ.tube.terminal x).val) (Subtype.ext e) }

/-- H4 for one request from its two halves. -/
theorem requestTarget_of {Z : Set S₀} (hθ : threadingTarget ρ) (hτ : returnTarget ρ Z) :
    requestTarget ρ Z := by
  obtain ⟨θ⟩ := hθ
  obtain ⟨τ, hZ⟩ := hτ
  exact ⟨⟨θ.chosen, τ.tube, τ.returned θ.chosen⟩, ⟨θ, rfl⟩, τ.covers, hZ⟩

/-- A point of a flow line of `Φ` that starts in `S`. -/
def OnTrackFrom (Φ : ThreadingContract.LocalMorseFlow R) (S : Set (W U)) (p : W U) : Prop :=
  ∃ y ∈ S, ∃ s : ℝ, (s, y) ∈ Φ.domain ∧ p = Φ.map s y

/-- Every point of the flow box of a tube is on a flow line from the source level. -/
theorem onTrack_of_mem_box {Φ : ThreadingContract.LocalMorseFlow R} {prot : Set (W U)}
    (tube : ThreadingContract.SameTrackTube R Φ S₀ S₁ prot) {p : W U}
    (hp : p ∈ tube.box.target) : OnTrackFrom Φ S₀ p := by
  have hs := tube.box.map_target hp
  have hf := tube.box_flow (tube.box.symm p).1 (tube.box.symm p).2 hs
  exact ⟨_, (tube.box.symm p).2.val.property, _, hf.1, by rw [← hf.2, tube.box.right_inv hp]⟩

/-- The target of a tube lies in its flow box. -/
theorem terminal_mem_box {Φ : ThreadingContract.LocalMorseFlow R} {prot : Set (W U)}
    (tube : ThreadingContract.SameTrackTube R Φ S₀ S₁ prot) (x : tube.source) :
    (tube.terminal x).val.val ∈ tube.box.target := by
  rw [← tube.box_end x]
  exact tube.box.map_source (by simpa using tube.segment_source 1 x)

end Request

/-! ## H4, the package -/
section H4
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B} {Pk : PackageR3 B F}

/-- ASSEMBLY, H4: threading and return for every request give the H4 output. -/
theorem h4_assembly (ha : H4aTarget Pk) (hb : H4bTarget Pk) : H4TargetAt Pk := by
  have hB := fun i j => requestTarget_of (ha.1 i j) (hb.1 i j)
  have hX := fun i j => requestTarget_of (ha.2.1 i j) (hb.2.1 i j)
  have hM := fun i j => requestTarget_of (ha.2.2 i j) (hb.2.2 i j)
  choose cB hB0 hB1 hB2 using hB
  choose cX hX0 hX1 hX2 using hX
  choose cM hM0 hM1 hM2 using hM
  exact ⟨{ H := ⟨cB, cX⟩, Hm := ⟨cM⟩, Bproduced := hB0, Xproduced := hX0, Mproduced := hM0, Bcovered := hB1, Xcovered := hX1, Mcovered := hM1,
           Bcollar := hB2, Mcollar := hM2, Xshadow := hX2 }⟩

/-- REDUCTION to the skeleton port: `H4TargetR3` for the legacy request family. -/
theorem H4Output.portH4 (Ho : H4Output Pk) : H4TargetR3 Pk.J.toLegacy := ⟨Ho.H⟩

/-- REDUCTION to the bridge: `h4RequestTarget`. -/
theorem H4Output.portRequest (Ho : H4Output Pk) : h4RequestTarget Pk.J :=
  h4RequestTarget_of_returns Pk.J Ho.H

/-- The `K⁻` track is not in the port's family: it is `Ho.Hm` (owner edit H4-1). -/
theorem H4Output.minus_same_tower (Ho : H4Output Pk) (i : ℕ)
    (j : Fin (Pk.T.Bconstructed (i+1)).count) :
    range (Ho.Hm.chosen i j).returned.chart ⊆ range ((Pk.T.Bconstructed (i+1)).tower j).e ∧
    range (Ho.H.Bchosen (i+1) j).returned.chart ⊆ range ((Pk.T.Bconstructed (i+1)).tower j).e := by
  constructor
  · have h := (Ho.Hm.chosen i j).returned.in_original_tower
    rwa [Pk.d.base.minus_target i j] at h
  · have h := (Ho.H.Bchosen (i+1) j).returned.in_original_tower
    rwa [show (Pk.J.toLegacy.Brequest (i+1) j).targetFrame.framed.tower =
      (Pk.T.Bconstructed (i+1)).tower j from Pk.J.Btarget (i+1) j] at h

end H4

/-! ## H5 -/
section H5
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B} {Pk : PackageR3 B F} {Ho : H4Output Pk}

/-- The larger own-region diagnostic follows from the lead support bound. -/
theorem bRegionSupport_of_R2 {Bmove : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U}
    (h : BsupportR2 Pk.d.base Ho.H Ho.Hm Bmove) : BRegionSupport Pk Ho Bmove :=
  ⟨h.1.trans (union_subset_union_right _ (Pk.a.bsys 0).casson_support),
    fun i => (h.2 i).trans (union_subset_union_right _ (Pk.a.bsys (i+1)).casson_support)⟩

/-- H3's one-move action, with the boundary condition, is a B side. -/
def BSide.ofOneMove (act : OneMoveActionR3 F.flow Pk.d Ho.H Ho.Hm)
    (hb : ∀ m t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth m 7) →
      (act.whitney m).map t x = x) : BSide Pk Ho where
  Bmove := act.Bmove
  whitney := act.whitney
  half_casson := act.half_casson
  half_whitney := act.half_whitney
  formula0 := act.formula0
  formula := act.formula
  start0 := act.start0
  start := act.start
  action0 := act.action0
  action := act.action
  support := act.support
  level := act.level
  boundary := hb
  offB := act.offB
  plus_transport := act.plus_transport

/-- CONDITIONAL: a B side with H3's support bound is H3's one-move action. -/
def BSide.toOneMove (b : BSide Pk Ho) (h : BsupportR2 Pk.d.base Ho.H Ho.Hm b.Bmove) :
    OneMoveActionR3 F.flow Pk.d Ho.H Ho.Hm where
  Bmove := b.Bmove
  whitney := b.whitney
  half_casson := b.half_casson
  half_whitney := b.half_whitney
  formula0 := b.formula0
  formula := b.formula
  start0 := b.start0
  start := b.start
  action0 := b.action0
  action := b.action
  support := h
  level := b.level
  offB := b.offB
  plus_transport := b.plus_transport

/-- The exact lead action is recovered without an extra support hypothesis. -/
def BSide.asOneMove (b : BSide Pk Ho) : OneMoveActionR3 F.flow Pk.d Ho.H Ho.Hm :=
  b.toOneMove b.support

/-- ASSEMBLY, H5: a B side and an X side for it. -/
theorem h5_assembly (h : ∃ b : BSide Pk Ho, H5XTarget b) : H5TargetAt Pk Ho := by
  obtain ⟨b, ⟨x⟩⟩ := h
  exact ⟨⟨b, x⟩⟩

/-- The motion of a compact chart under an ambient isotopy. -/
def motionOf (w : Section10SkeletonR2.AmbientIsotopyR2 U) {K : Type} [TopologicalSpace K]
    {S : Set (W U)} (χ : C(K, S)) : C(unitInterval × K, W U) :=
  ⟨fun tz => w.map tz.1 (χ tz.2).val,
    w.joint.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (χ.continuous.comp continuous_snd)))⟩

/-- FINDING (formula fields carry no information): the formula of a tower is the motion
of its returned chart under `whitney`; `start` and `action` hold for every isotopy. -/
theorem formula_eq_motionOf (b : BSide Pk Ho) (i : ℕ) (j : Fin (Pk.T.Bconstructed (i+1)).count) :
    b.formula i j = motionOf (b.whitney (i+1)) (Ho.Hm.chosen i j).returned.chart := by
  exact ContinuousMap.ext fun tz => (b.action i j tz.1 tz.2).symm

/-- The prescribed motion of the port read off an H5 output. -/
def H5Output.motion (I : H5Output Pk Ho) : PrescribedMotionR3 Ho.H where
  Bformula := fun i j => motionOf (I.b.Bmove i) (Ho.H.Bchosen i j).returned.chart
  Xformula := I.x.formula
  Bstart := fun i _ _ => (I.b.Bmove i).initial _
  Xstart := I.x.start

/-- CONDITIONAL REDUCTION to the UNEDITED port record `WhitneyActionR3`, under the three
conditions the port imposes on the whole concatenated motion: support in the `K⁺` tubes
only, and boundary and level for all times (hence for the Casson half). -/
def H5Output.toPort (I : H5Output Pk Ho)
    (hs : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target)
    (hb : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth i 7) →
      (I.b.Bmove i).map t x = x)
    (hl : ∀ i t, (I.b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7) :
    WhitneyActionR3 (Pk.N.toLegacy Pk.X) Ho.H I.motion where
  Bmove := I.b.Bmove
  Xmove := I.x.Xmove
  Bsupport := hs
  Xsupport := I.x.support
  local_supports := I.x.local_supports
  Bboundary := hb
  Xboundary := I.x.boundary
  Blevel := hl
  Xlevel := I.x.level
  Bcoordinate_action := fun _ _ _ _ => rfl
  Xcoordinate_action := I.x.action
  offB := I.b.offB
  delta := fun i k a => by
    cases a with
    | inl a => exact I.x.delta i k (Sum.inl a)
    | inr a => cases a with
      | inl a => exact I.x.delta i k (Sum.inr (Sum.inl a))
      | inr a => exact I.x.delta i k (Sum.inr (Sum.inr a))

section Port
variable (I : H5Output Pk Ho)
  (hs : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target)
  (hb : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth i 7) →
    (I.b.Bmove i).map t x = x)
  (hl : ∀ i t, (I.b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7)

/-- H6 reads the SAME sets from the port action as from the H5 output. -/
theorem toPort_movedDescending (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three) :
    H2R5PortH6.movedDescending (I.toPort hs hb hl) i k = movedD Pk I.x.Xmove i k := rfl

theorem toPort_movedAscending (i : ℕ) (a : AIndex Pk.T i) :
    H2R5PortH6.movedAscending (I.toPort hs hb hl) i a = movedA Pk I.b.Bmove i a := by
  cases a with
  | inl a => rfl
  | inr a => cases a <;> rfl

theorem toPort_removed (i : ℕ) : (I.toPort hs hb hl).removed i = I.removed i := rfl
theorem toPort_added (i : ℕ) : (I.toPort hs hb hl).added i = I.added i := rfl

/-- CONDITIONAL REDUCTION to the skeleton port's `H5TargetR3` (its `whitney_formula`
relation is an abstract field of `RemainingGeometryR3`, hence a hypothesis). -/
theorem H5Output.portH5 (I : H5Output Pk Ho)
    (hs : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target)
    (hb : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth i 7) →
      (I.b.Bmove i).map t x = x)
    (hl : ∀ i t, (I.b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7)
    (D : RemainingGeometryR3 R)
    (hw : D.whitney_formula O.ends B.core (Pk.T.withPostPass Pk.X) Pk.J.toLegacy Ho.H I.motion) :
    H5TargetR3 R D (Pk.N.toLegacy Pk.X) Ho.H :=
  ⟨I.motion, hw, ⟨I.toPort hs hb hl⟩⟩

end Port

/-! ### Findings on the support bounds -/

theorem secondHalf_one : secondHalf 1 = 1 := Subtype.ext (by simp [secondHalf])

/-- FINDING. Every post-Casson intersection point of a `d` with an `a` of `B_m` lies in
the support of the Whitney motion of chunk `m` (otherwise it survives, against `offB`). -/
theorem whitney_point_in_support (b : BSide Pk Ho) (m : ℕ)
    (k : Fin (B.core.raw.Bhandles m).three) (j : Fin (B.core.raw.Bhandles m).two)
    (s s' : Sphere2) (h : ((Pk.a.bsys m).d k s).val = ((Pk.a.bsys m).a j s').val) :
    ((Pk.a.bsys m).d k s).val ∈ (b.whitney m).support := by
  by_contra hn
  have h1 : (b.Bmove m).map 1 ((B.core.raw.Bhandles m).descending k s).val =
      ((Pk.a.bsys m).d k s).val := by
    have h2 := b.half_whitney m 1 ((B.core.raw.Bhandles m).descending k s).val
    rw [secondHalf_one, ← (Pk.a.bsys m).d_eq] at h2
    rw [h2]
    exact (b.whitney m).fixed_outside 1 _ hn
  refine Set.disjoint_left.mp (b.offB m k j) ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, h1⟩ ⟨_, ⟨s', rfl⟩, ?_⟩
  rw [h, (Pk.a.bsys m).a_eq]
  rfl

/-- FINDING. For H3's one-move action: every RAW descending point whose post-Casson
position is an intersection point lies in the support of the concatenated motion. -/
theorem oneMove_raw_in_support (act : OneMoveActionR3 F.flow Pk.d Ho.H Ho.Hm) (m : ℕ)
    (k : Fin (B.core.raw.Bhandles m).three) (j : Fin (B.core.raw.Bhandles m).two)
    (s s' : Sphere2) (h : ((Pk.a.bsys m).d k s).val = ((Pk.a.bsys m).a j s').val) :
    ((B.core.raw.Bhandles m).descending k s).val ∈ (act.Bmove m).support := by
  by_contra hn
  have hfix := fun t => (act.Bmove m).fixed_outside t _ hn
  have hc : (Pk.a.bsys m).casson.map 1 ((B.core.raw.Bhandles m).descending k s).val =
      ((B.core.raw.Bhandles m).descending k s).val := by
    rw [← act.half_casson m 1]
    exact hfix _
  refine Set.disjoint_left.mp (act.offB m k j) ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hfix 1⟩
    ⟨_, ⟨s', rfl⟩, ?_⟩
  have h3 : ((B.core.raw.Bhandles m).ascending j s').val =
      ((B.core.raw.Bhandles m).descending k s).val := by
    rw [← (Pk.a.bsys m).a_eq, ← h, (Pk.a.bsys m).d_eq, hc]
  exact h3

/-- FINDING (compiled part). Under H3's support bound `BsupportR2`, such a raw point of
chunk `0` is in the Casson support or on a flow line from the level of the `K⁺` copies.
(An intersection point of `d` and `a` is on no flow line that reaches another level:
ARGUED in `SPEC.md` §5; so the bound holds only through the Casson support.) -/
theorem oneMove_point_on_track_or_casson_zero (act : OneMoveActionR3 F.flow Pk.d Ho.H Ho.Hm)
    (k : Fin (B.core.raw.Bhandles 0).three) (j : Fin (B.core.raw.Bhandles 0).two)
    (s s' : Sphere2) (h : ((Pk.a.bsys 0).d k s).val = ((Pk.a.bsys 0).a j s').val) :
    ((B.core.raw.Bhandles 0).descending k s).val ∈ (Pk.a.bsys 0).casson.support ∨
      ∃ jj, OnTrackFrom (Pk.J.Brequest 0 jj).flow (Pk.T.BthreadLevel 0)
        ((B.core.raw.Bhandles 0).descending k s).val := by
  rcases act.support.1 (oneMove_raw_in_support act 0 k j s s' h) with hp | hp
  · obtain ⟨jj, hjj⟩ := mem_iUnion.mp hp
    exact Or.inr ⟨jj, onTrack_of_mem_box _ hjj⟩
  · exact Or.inl hp

/-- The same for chunk `i+1`: Casson support, a `K⁺` track or a `K⁻` track. -/
theorem oneMove_point_on_track_or_casson_succ (act : OneMoveActionR3 F.flow Pk.d Ho.H Ho.Hm)
    (i : ℕ) (k : Fin (B.core.raw.Bhandles (i+1)).three)
    (j : Fin (B.core.raw.Bhandles (i+1)).two) (s s' : Sphere2)
    (h : ((Pk.a.bsys (i+1)).d k s).val = ((Pk.a.bsys (i+1)).a j s').val) :
    ((B.core.raw.Bhandles (i+1)).descending k s).val ∈ (Pk.a.bsys (i+1)).casson.support ∨
      (∃ jj, OnTrackFrom (Pk.J.Brequest (i+1) jj).flow (Pk.T.BthreadLevel (i+1))
        ((B.core.raw.Bhandles (i+1)).descending k s).val) ∨
      ∃ jj, OnTrackFrom (Pk.d.base.minusRequest i jj).flow (Pk.T.M1 i)
        ((B.core.raw.Bhandles (i+1)).descending k s).val := by
  rcases act.support.2 i (oneMove_raw_in_support act (i+1) k j s s' h) with (hp | hp) | hp
  · obtain ⟨jj, hjj⟩ := mem_iUnion.mp hp
    exact Or.inr (Or.inl ⟨jj, onTrack_of_mem_box _ hjj⟩)
  · obtain ⟨jj, hjj⟩ := mem_iUnion.mp hp
    exact Or.inr (Or.inr ⟨jj, onTrack_of_mem_box _ hjj⟩)
  · exact Or.inl hp

/-- Two successive tricks (the second on the sheets moved by the first) remove both
pairs and nothing else. -/
theorem RemovesPair.comp {h h' : W U → W U} {D A : Set (W U)} {p q p' q' : W U}
    (t : RemovesPair h D A p q) (t' : RemovesPair h' (h '' D) A p' q') :
    (h' ∘ h) '' D ∩ A = (D ∩ A) \ ({p, q} ∪ {p', q'}) := by
  rw [image_comp, t'.result, t.result, Set.sdiff_sdiff]

/-- Set-level rejection: a second trick on the pair of a first trick is impossible
("never two formulas on one Whitney pair"). -/
theorem two_tricks_rejected {h h' : W U → W U} {D A : Set (W U)} {p q : W U}
    (t : RemovesPair h D A p q) : ¬ RemovesPair h' (h '' D) A p q := by
  intro t'
  have hp := t'.mem_p
  rw [t.result] at hp
  exact hp.2 (mem_insert _ _)

end H5

/-! ### Finding on the unedited port record -/
section Legacy
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddleR3 Bc} {N : PassNormalizationR3 T}
  {J : RequestFamilyR3 T} {H : ReturnedFamilyR3 J} {M : PrescribedMotionR3 H}

/-- FINDING (compiled part), for the UNEDITED port record: every point of a raw
descending sphere of `B_i` on an ascending sphere of `B_i` is on a flow line from the
level of the `K⁺` copies. So `WhitneyActionR3.Bsupport` with `offB` excludes every
honest configuration with an intersection point (ARGUED: such a point is on no flow
line reaching another level). -/
theorem legacy_point_on_track (I : WhitneyActionR3 N H M) (i : ℕ)
    (k : Fin (Bc.raw.Bhandles i).three) (j : Fin (Bc.raw.Bhandles i).two) (p : W U)
    (hd : p ∈ T.Bdescending i k) (ha : p ∈ T.Bascending i j) :
    ∃ jj, OnTrackFrom (J.Brequest i jj).flow (T.BthreadLevel i) p := by
  have hp : p ∈ (I.Bmove i).support := by
    by_contra hn
    exact Set.disjoint_left.mp (I.offB i k j) ⟨p, hd, (I.Bmove i).fixed_outside 1 p hn⟩ ha
  obtain ⟨jj, hjj⟩ := mem_iUnion.mp (I.Bsupport i hp)
  exact ⟨jj, onTrack_of_mem_box _ hjj⟩

end Legacy

/-! ### The frozen statements -/
section Statements
variable {R : OriginalRealization U}

/-- ASSEMBLY: H4 from its two halves, for all packages. -/
theorem h4Statement_of_subtargets
    (ha : ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (F : FlowExportR3 B) (Pk : PackageR3 B F),
      H4aTarget Pk)
    (hb : ∀ (O : H1.H1Output R) (B : BlueprintR21 O) (F : FlowExportR3 B) (Pk : PackageR3 B F),
      H4bTarget Pk) : H4Statement R :=
  fun O B F Pk => h4_assembly (ha O B F Pk) (hb O B F Pk)

/-- ASSEMBLY: the joint statement from H4 and H5. -/
theorem h45_of_h4_h5 (h4 : H4Statement R) (h5 : H5Statement R) : H45Statement R :=
  fun O B F Pk => (h4 O B F Pk).elim fun Ho => ⟨Ho, h5 O B F Pk Ho⟩

/-- CHAIN: H3 (revision 3) and the joint statement give, for every blueprint with the
H2-side hypotheses and every flow export, a package, an H4 output and a Whitney action. -/
theorem chain_h3_h45 (h3 : H3StatementR3 R) (h45 : H45Statement R)
    (O : H1.H1Output R) (B : BlueprintR21 O) (F : FlowExportR3 B) (hB : Hypotheses B) :
    ∃ (Pk : PackageR3 B F) (Ho : H4Output Pk), H5TargetAt Pk Ho :=
  (h3 O B F hB).elim fun Pk => ⟨Pk, h45 O B F Pk⟩

end Statements
end Poincare4D.H45
