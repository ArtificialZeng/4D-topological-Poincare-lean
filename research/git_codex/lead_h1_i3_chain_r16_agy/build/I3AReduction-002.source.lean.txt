import I3AStatements

/-! # H1 Improvement 3 — Compiled Reduction `i3GeometryW_of_leaves` (`I3AReduction`) -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3A
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Collar I3StrictLower I3SmoothMiddle I3UpperSide I3AttachingCircle I3AttachingAnnulus
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem pathIn_ext {X : Set (W U)} {a b : X} {α β : Path a.val b.val}
    {hα : ∀ t, α t ∈ X} {hβ : ∀ t, β t ∈ X} (h : α = β) :
    pathIn (p := a) (q := b) α hα = pathIn (p := a) (q := b) β hβ := by subst h; rfl

private theorem relGenerated_kills {X : Set (W U)} {s : Side} {k : ℕ}
    {side : Fin k → Side} {p q : Fin k → W U} {γ : ∀ i, Path (p i) (q i)}
    (hγX : ∀ i t, γ i t ∈ X)
    (hkill : ∀ (i : Fin k) (_hsi : side i = s)
      (hp : p i ∈ X ∩ sideSet U s) (hq : q i ∈ X ∩ sideSet U s),
      ∃ δ : Path (⟨p i, hp⟩ : ↥(X ∩ sideSet U s)) ⟨q i, hq⟩,
        (pathIn (p := ⟨p i, hp.1⟩) (q := ⟨q i, hq.1⟩) (γ i) (hγX i)).Homotopic
          (δ.map (f := ⇑(inc (X ∩ sideSet U s) X inter_subset_left))
            (inc (X ∩ sideSet U s) X inter_subset_left).continuous))
    {a b : W U} {ha : a ∈ X ∩ sideSet U s} {hb : b ∈ X ∩ sideSet U s} {α : Path a b}
    (hrel : RelGenerated X s side p q γ ha hb α) :
    ∃ (hα : ∀ t, α t ∈ X) (δ : Path (⟨a, ha⟩ : ↥(X ∩ sideSet U s)) ⟨b, hb⟩),
      (pathIn (p := ⟨a, ha.1⟩) (q := ⟨b, hb.1⟩) α hα).Homotopic
        (δ.map (f := ⇑(inc (X ∩ sideSet U s) X inter_subset_left))
          (inc (X ∩ sideSet U s) X inter_subset_left).continuous) := by
  let iS := inc (X ∩ sideSet U s) X inter_subset_left
  induction hrel with
  | of_side ha hb α hα =>
    refine ⟨fun t => (hα t).1, pathIn (p := ⟨_, ha⟩) (q := ⟨_, hb⟩) α hα, ?_⟩
    have heq : pathIn (p := ⟨_, ha.1⟩) (q := ⟨_, hb.1⟩) α (fun t => (hα t).1) =
        (pathIn (p := ⟨_, ha⟩) (q := ⟨_, hb⟩) α hα).map iS.continuous := by
      apply Path.ext; funext t; exact Subtype.ext rfl
    rw [heq]; exact Path.Homotopic.refl _
  | of_gen i hsi hp hq =>
    exact ⟨hγX i, hkill i hsi hp hq⟩
  | of_homotopic hα hβ hH _ ih =>
    obtain ⟨hβ', δ, hδ⟩ := ih
    refine ⟨hα, δ, hH.trans ?_⟩
    rwa [pathIn_ext (hα := hβ) (hβ := hβ') rfl]
  | @of_symm _ _ ha' hb' α' _ ih =>
    obtain ⟨hα, δ, hδ⟩ := ih
    refine ⟨fun t => hα (unitInterval.symm t), δ.symm, ?_⟩
    have h1 : pathIn (p := ⟨_, hb'.1⟩) (q := ⟨_, ha'.1⟩) α'.symm (fun t => hα (unitInterval.symm t)) =
        (pathIn (p := ⟨_, ha'.1⟩) (q := ⟨_, hb'.1⟩) α' hα).symm := by
      apply Path.ext; funext t; exact Subtype.ext rfl
    have h2 : δ.symm.map iS.continuous = (δ.map iS.continuous).symm := by
      apply Path.ext; funext t; exact Subtype.ext rfl
    rw [h1, h2]
    obtain ⟨H⟩ := hδ
    exact ⟨{
      toFun := fun z => H (z.1, unitInterval.symm z.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
      map_zero_left := fun t => H.apply_zero (unitInterval.symm t)
      map_one_left := fun t => H.apply_one (unitInterval.symm t)
      prop' := fun u t ht => by rcases ht with rfl | rfl <;> [simpa using H.target u; simpa using H.source u] }⟩
  | @of_trans _ _ _ ha' hb' hc' α' β' _ _ ih1 ih2 =>
    obtain ⟨hα, δ1, hδ1⟩ := ih1
    obtain ⟨hβ, δ2, hδ2⟩ := ih2
    have hαβ : ∀ t, (α'.trans β') t ∈ X := fun t => by
      rw [Path.trans_apply]; split_ifs <;> [exact hα _; exact hβ _]
    refine ⟨hαβ, δ1.trans δ2, ?_⟩
    have h1 : pathIn (p := ⟨_, ha'.1⟩) (q := ⟨_, hc'.1⟩) (α'.trans β') hαβ =
        (pathIn (p := ⟨_, ha'.1⟩) (q := ⟨_, hb'.1⟩) α' hα).trans
          (pathIn (p := ⟨_, hb'.1⟩) (q := ⟨_, hc'.1⟩) β' hβ) := by
      apply Path.ext; funext t; apply Subtype.ext
      change (α'.trans β') t = ((pathIn (p := ⟨_, ha'.1⟩) (q := ⟨_, hb'.1⟩) α' hα).trans
        (pathIn (p := ⟨_, hb'.1⟩) (q := ⟨_, hc'.1⟩) β' hβ) t).val
      simp only [Path.trans_apply]; split_ifs <;> rfl
    have h2 : (δ1.trans δ2).map iS.continuous = (δ1.map iS.continuous).trans (δ2.map iS.continuous) := by
      apply Path.ext; funext t; apply Subtype.ext
      change (iS ((δ1.trans δ2) t)).val = (((δ1.map iS.continuous).trans (δ2.map iS.continuous)) t).val
      simp only [Path.trans_apply]; split_ifs <;> rfl
    rw [h1, h2]; exact hδ1.hcomp hδ2

theorem inv3_of_generators_killed {X : Set (W U)} {k : ℕ}
    {side : Fin k → Side} {p q : Fin k → W U} {γ : ∀ i, Path (p i) (q i)}
    (hGen : GeneratesRelPi1 X side p q γ)
    (hkill : ∀ i, ∃ δ : Path (⟨p i, hGen.2.1 i⟩ : ↥(X ∩ sideSet U (side i))) ⟨q i, hGen.2.2.1 i⟩,
      (pathIn (p := ⟨p i, (hGen.2.1 i).1⟩) (q := ⟨q i, (hGen.2.2.1 i).1⟩) (γ i) (hGen.1 i)).Homotopic
        (δ.map (f := ⇑(inc (X ∩ sideSet U (side i)) X inter_subset_left))
          (inc (X ∩ sideSet U (side i)) X inter_subset_left).continuous)) :
    Inv3 X := by
  have hside (s : Side) : RelativePi1Zero (X ∩ sideSet U s) X inter_subset_left := by
    intro a b α
    let α' : Path a.val b.val := α.map continuous_subtype_val
    have hα' : ∀ t, α' t ∈ X := fun t => (α t).property
    have hrel := hGen.2.2.2 s a.val b.val a.property b.property α' hα'
    obtain ⟨hα'', δ, hδ⟩ := relGenerated_kills hGen.1 (fun i hsi hp hq => by
      subst hsi; exact hkill i) hrel
    refine ⟨δ, ?_⟩
    have heq : α = pathIn (p := ⟨a.val, a.property.1⟩) (q := ⟨b.val, b.property.1⟩) α' hα'' := by
      apply Path.ext; funext t; exact Subtype.ext rfl
    rwa [heq]
  exact ⟨hside .bottom, hside .top⟩

/-! ## Step 2: Whisker / homotopy transfer of `GeneratesRelPi1` -/

theorem generatesRelPi1_of_whiskered {X : Set (W U)} {k : ℕ}
    {side : Fin k → Side} {p q p' q' : Fin k → W U}
    {γ : ∀ i, Path (p i) (q i)}
    (left : ∀ i, Path (p' i) (p i)) (right : ∀ i, Path (q i) (q' i))
    (lower : ∀ i, Path (p' i) (q' i))
    (ηL : ∀ i, (((left i).trans (γ i)).trans (right i)).Homotopy (lower i))
    (hleft : ∀ i t, left i t ∈ X ∩ sideSet U (side i))
    (hright : ∀ i t, right i t ∈ X ∩ sideSet U (side i))
    (hηL : ∀ i z, ηL i z ∈ X)
    (hGen : GeneratesRelPi1 X side p q γ) :
    GeneratesRelPi1 X side p' q' lower := by
  have hlowX (i : Fin k) (t : unitInterval) : lower i t ∈ X := by
    have h := hηL i (1, t); rwa [(ηL i).apply_one] at h
  have hp' (i : Fin k) : p' i ∈ X ∩ sideSet U (side i) := (left i).source ▸ hleft i 0
  have hq' (i : Fin k) : q' i ∈ X ∩ sideSet U (side i) := (right i).target ▸ hright i 1
  refine ⟨hlowX, hp', hq', ?_⟩
  intro s a b ha hb α hα
  have hrel := hGen.2.2.2 s a b ha hb α hα
  clear hα
  induction hrel with
  | of_side ha hb α hαs => exact .of_side ha hb α hαs
  | of_homotopic hα' hβ' hH _ ih => exact .of_homotopic hα' hβ' hH ih
  | of_symm _ ih => exact .of_symm ih
  | of_trans _ _ ih1 ih2 => exact .of_trans ih1 ih2
  | of_gen i hsi hp hq =>
    subst hsi
    let lX : Path (⟨p' i, (hp' i).1⟩ : X) ⟨p i, hp.1⟩ := pathIn (left i) (fun t => (hleft i t).1)
    let γX : Path (⟨p i, hp.1⟩ : X) ⟨q i, hq.1⟩ := pathIn (γ i) (hGen.1 i)
    let rX : Path (⟨q i, hq.1⟩ : X) ⟨q' i, (hq' i).1⟩ := pathIn (right i) (fun t => (hright i t).1)
    let lowX : Path (⟨p' i, (hp' i).1⟩ : X) ⟨q' i, (hq' i).1⟩ := pathIn (lower i) (hlowX i)
    have hH : ((lX.trans γX).trans rX).Homotopic lowX :=
      ⟨homotopyIn (ηL i) (hηL i)
        (fun t => by
          change (((lX.trans γX).trans rX) t).val = (((left i).trans (γ i)).trans (right i)) t
          simp only [Path.trans_apply]; split_ifs <;> rfl)
        (fun _ => rfl)⟩
    have hunw : γX.Homotopic ((lX.symm.trans lowX).trans rX.symm) :=
      homotopic_unwhisker lX rX γX lowX hH
    let β : Path (p i) (q i) := ((left i).symm.trans (lower i)).trans (right i).symm
    have hβX : ∀ t, β t ∈ X := fun t => by
      dsimp [β]; rw [Path.trans_apply]; split_ifs
      · rw [Path.trans_apply]; split_ifs
        · exact (hleft i _).1
        · exact hlowX i _
      · exact (hright i _).1
    have hβeq : pathIn (p := ⟨p i, hp.1⟩) (q := ⟨q i, hq.1⟩) β hβX =
        (lX.symm.trans lowX).trans rX.symm := by
      apply Path.ext; funext t; apply Subtype.ext
      change (((left i).symm.trans (lower i)).trans (right i).symm) t =
        (((lX.symm.trans lowX).trans rX.symm) t).val
      simp only [Path.trans_apply]; split_ifs <;> rfl
    refine .of_homotopic (hGen.1 i) hβX (hβeq.symm ▸ hunw) ?_
    exact .of_trans (.of_trans (.of_symm (.of_side (hp' i) hp (left i) (hleft i)))
      (.of_gen i rfl (hp' i) (hq' i))) (.of_symm (.of_side hq (hq' i) (right i) (hright i)))

/-! ## Step 3: Zero `cutCount` ⇒ disks lie in `X` ⇒ `Inv3 X` -/

private theorem connected_subset_interior_of_disjoint_frontier {X A : Set (W U)}
    (hconn : IsConnected A) (hmeet : (A ∩ interior X).Nonempty) (hdisj : Disjoint A (frontier X)) :
    A ⊆ interior X := by
  have hsub : A ⊆ interior X ∪ (closure X)ᶜ := by
    intro x hx
    by_contra h
    simp only [mem_union, mem_compl_iff, not_or, not_not] at h
    exact Set.disjoint_left.mp hdisj hx ⟨h.2, h.1⟩
  have hsep : Disjoint (interior X) (closure X)ᶜ :=
    disjoint_iff_inter_eq_empty.mpr (by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hx => subset_closure (interior_subset hx))
  exact hconn.isPreconnected.subset_left_of_subset_union
    isOpen_interior isClosed_closure.isOpen_compl hsep hsub hmeet

theorem inv3_of_zero_cutCount {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {k : ℕ}
    {side : Fin k → Side} {p' q' : Fin k → W U} {lower : ∀ i, Path (p' i) (q' i)}
    (hGen : GeneratesRelPi1 X side p' q' lower)
    (D : TransverseDiskFamily R m b X N side p' q' lower) (h0 : D.cutCount = 0) :
    Inv3 X := by
  have hdisj := D.cutCount_zero_iff.mp h0
  apply inv3_of_generators_killed hGen
  intro i
  have hconn : IsConnected (D.read i '' closedBall (0 : ℂ) 1) :=
    ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩).image
      (D.read i) (D.smooth i).continuous.continuousOn
  have hmeet : (D.read i '' closedBall (0 : ℂ) 1 ∩ interior X).Nonempty := by
    refine ⟨D.read i (lowerSemicircle 0 : ℂ), ⟨(lowerSemicircle 0 : ℂ), (lowerSemicircle 0).2, rfl⟩, ?_⟩
    rw [D.lower_bdy i 0, (longitudePath (lower i)).source, ← (lower i).source]
    exact (D.lower_interior i 0).1
  have hdiskX : ∀ z : ClosedDisk, D.read i z.val ∈ X := fun z =>
    interior_subset (connected_subset_interior_of_disjoint_frontier hconn hmeet (hdisj i)
      ⟨z.val, z.2, rfl⟩)
  let F : C(ClosedDisk, W U) :=
    ⟨fun z => D.read i z.val, (D.smooth i).continuous.comp continuous_subtype_val⟩
  have hUmem : ∀ t, D.upper i t ∈ X ∩ sideSet U (side i) := fun t => by
    refine ⟨?_, (D.upper_in_side i t).1⟩
    obtain ⟨u, hu⟩ := longitude_surjective t
    have h1 : D.read i (upperSemicircle u : ℂ) = D.upper i t := by
      rw [D.upper_bdy i u]; exact congrArg (D.upper i) hu
    rw [← h1]; exact hdiskX (upperSemicircle u)
  let δS : Path (⟨p' i, hGen.2.1 i⟩ : ↥(X ∩ sideSet U (side i))) ⟨q' i, hGen.2.2.1 i⟩ :=
    pathIn (D.upper i) hUmem
  refine ⟨δS, ?_⟩
  have hH1 : ∀ z, ((longitudeHom (lower i)).trans
      ((diskReadHomotopy F (D.lower_bdy i) (D.upper_bdy i)).trans
        (longitudeHom (D.upper i)).symm)) z ∈ X := fun z =>
    trans_mem _ _ (fun w => longitudeHom_mem (lower i) (hGen.1 i) w)
      (trans_mem _ _ (fun w => hdiskX (diskQuotient w))
        (fun w => longitudeHom_mem (D.upper i) (fun t => (hUmem t).1) (unitInterval.symm w.1, w.2))) z
  exact ⟨homotopyIn _ hH1 (fun _ => rfl) (fun _ => rfl)⟩

/-! ## Step 4: Deterministic induction on `cutCount` and `i3GeometryW_of_leaves` -/

theorem iterProg_of_transverseDiskFamily {R : OriginalRealization U} {m b n : ℕ}
    (hL4 : InnermostSubdiskSiteLeaf R)
    (hL5 : TwoHandleInv2PreservationLeaf U)
    (hL6 : TwoHandleRelPi1TransportLeaf U)
    {k : ℕ} (side : Fin k → Side) (p' q' : Fin k → W U) (lower : ∀ i, Path (p' i) (q' i)) :
    ∀ (c : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
      InvUpTo 2 n X → GeneratesRelPi1 X side p' q' lower →
      (D : TransverseDiskFamily R m b X N side p' q' lower) → D.cutCount = c →
      iterProg (stepW i3Allowed) c (band R m b) X N (fun Y _ => InvUpTo 3 n Y)
  | 0, X, N, _, hInv2, hGen, D, hc => by
    have h3 : Inv3 X := inv3_of_zero_cutCount hGen D hc
    exact ⟨fun _ => hInv2.1 (by omega), fun _ => hInv2.2.1 (by omega), fun _ => h3,
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  | c + 1, X, N, hX, hInv2, hGen, D, hc => by
    obtain ⟨mode, S, O, h2, hO, hSO, hOB, hdisj, hnext⟩ :=
      hL4 m b X N side p' q' lower D c hc
    refine ⟨mode, 1, fun _ => S, ?_, ?_, O, hO, fun _ => hSO, hOB, ?_⟩
    · intro _; exact le_of_eq h2.1
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
    · intro Res
      have hOcomp : IsCompact (closure O) :=
        (R.exhaustion.isCompact b).of_isClosed_subset isClosed_closure
          (closure_minimal (hOB.trans fun w hw => by rw [R.exhaustion_eq b]; exact hw.2.le)
            (R.exhaustion.isCompact b).isClosed)
      have hInv2' := hL5 n X N hX mode S h2 O hO hOcomp Res hInv2
      have hGen' := hL6 X N hX (hInv2.2.1 (by omega)) mode S h2 O hO hOcomp Res
        side p' q' lower hdisj hGen
      obtain ⟨D', hD'⟩ := hnext Res
      exact iterProg_of_transverseDiskFamily hL4 hL5 hL6 side p' q' lower
        c Res.tail Res.neat Res.closed hInv2' hGen' D' hD'

/-- T2 MAIN REDUCTION: `i3GeometryW R` follows unconditionally from leaves L1, L3, L4, L5, L6. -/
theorem i3GeometryW_of_leaves (R : OriginalRealization U)
    (hL1 : FiniteRelPi1GenLeaf R)
    (hL3 : EmbeddedTransverseDiskFamilyLeaf R)
    (hL4 : InnermostSubdiskSiteLeaf R)
    (hL5 : TwoHandleInv2PreservationLeaf U)
    (hL6 : TwoHandleRelPi1TransportLeaf U) :
    i3GeometryW R := by
  refine ⟨1, ?_⟩
  intro m n hn X N hX hInv2 hdeep h htail
  obtain ⟨k, side, p, q, γ, hGen⟩ := hL1 m n hn X N hX hInv2 hdeep h htail
  obtain ⟨b, hb, δ, Δ, hδside, hΔband, _⟩ :=
    finite_original_side_homotopies_in_band R m h side p q γ
      (fun i => (hGen.2.1 i).2) (fun i => (hGen.2.2.1 i).2)
      (fun i t => hdeep (hGen.1 i t))
  have hγband (i : Fin k) (t : unitInterval) : γ i t ∈ X ∩ band R m b :=
    ⟨hGen.1 i t, (Δ i).apply_zero t ▸ hΔband i (0, t)⟩
  have hδband (i : Fin k) (t : unitInterval) : δ i t ∈ sideSet U (side i) ∩ band R m b :=
    ⟨hδside i t, (Δ i).apply_one t ▸ hΔband i (1, t)⟩
  obtain ⟨p', q', left, right, lower, ηL, hleft, hright, hηL, ⟨D⟩⟩ :=
    hL3 m b X N side p q γ δ Δ hγband hδband hΔband
  have hGen' : GeneratesRelPi1 X side p' q' lower :=
    generatesRelPi1_of_whiskered left right lower ηL
      (fun i t => (hleft i t).1) (fun i t => (hright i t).1) (fun i z => (hηL i z).1) hGen
  exact ⟨b, hb, D.cutCount,
    iterProg_of_transverseDiskFamily hL4 hL5 hL6 side p' q' lower D.cutCount X N hX hInv2 hGen' D rfl⟩

/-- Official non-vacuous `i3GeometryR2 R` under the already-proved handle model. -/
theorem i3GeometryR2_of_leaves (R : OriginalRealization U)
    (hL1 : FiniteRelPi1GenLeaf R) (hL3 : EmbeddedTransverseDiskFamilyLeaf R)
    (hL4 : InnermostSubdiskSiteLeaf R) (hL5 : TwoHandleInv2PreservationLeaf U)
    (hL6 : TwoHandleRelPi1TransportLeaf U) :
    i3GeometryR2 R :=
  improvementGeometry_mono (seqR2_of_seqW
    (handleNeatTargetR2_attach_of_splitR21
      (handleModelExistsTargetR21_of_split handleCollarTarget_holds
        handleTubularTarget_holds_unconditional handleNormalFormTarget_holds)
      (handleNeatModelTargetR21_holds U) HM.modelRetractTarget_holds handleGlueTarget_holds) _)
    (i3GeometryW_of_leaves R hL1 hL3 hL4 hL5 hL6)

end Poincare4D.H1.Handle.I3A
