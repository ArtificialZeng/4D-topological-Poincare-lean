import H3YStatementsR5F
import H3XFinalR5Audit
import H3XR5Nonvacuity

/-! # H3YChecksR5F — Compiled obstruction and exclusion checks for R5F -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3Y
open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5Port H2R5PortBridge H3 H3X H345
open FiniteBranchingPlumbingTower Consumers ThreadingContract

section SceneChecks
variable {S : H3SceneR5F}

theorem sceneR5F_slabCount_ge_five (M : MiddleR5F S) : 5 ≤ S.slabCount := by
  simpa using Fintype.card_le_of_injective M.slab M.slab_injective
theorem sceneR5F_blocks_nonconstant_heights (M : MiddleR5F S) (i : ℕ) :
    (∀ x y : S.N7 i, S.height x.val = S.height y.val) ∧
    (∀ x y : S.M1 i, S.height x.val = S.height y.val) ∧
    (∀ x y : S.M2 i, S.height x.val = S.height y.val) :=
  ⟨fun x y => (M.N7_level i x).trans (M.N7_level i y).symm,
   fun x y => (M.M2_level i ⟨x.val, S.M1_sub_M2 i x.property⟩).trans
     (M.M2_level i ⟨y.val, S.M1_sub_M2 i y.property⟩).symm,
   fun x y => (M.M2_level i x).trans (M.M2_level i y).symm⟩
theorem sceneR5F_blocks_nonconstant_characteristic_B (M : MiddleR5F S) (i : ℕ)
    (x : S.FixedCharB i) : S.charBHeight i x = S.Bcut1 i := by
  have hx : S.charBVal i x ∈ S.N7 i := S.Bmiddle_sub_N7 i (S.charB_in_Bmiddle i x)
  have hh := (M.N7_level i ⟨S.charBVal i x, hx⟩).trans (M.N7_height_eq i)
  rw [S.B_height i x] at hh
  have hd : H3.dir i ≠ 0 := by unfold H3.dir; split <;> norm_num
  exact mul_left_cancel₀ (mul_ne_zero hd (ne_of_gt (S.Bscale_pos i))) (add_left_cancel hh)
theorem sceneR5F_blocks_nonconstant_characteristic_X (M : MiddleR5F S) (i : ℕ)
    (x : S.FixedCharX i) : S.charXHeight i x = S.Xcut1 i := by
  have hm : S.charXVal i x ∈ S.M1 i := by
    have hmem := S.charX_in_Xmiddle i x; rw [← M.M1_middle i] at hmem; exact hmem.1
  have hx : S.charXVal i x ∈ S.M2 i := S.M1_sub_M2 i hm
  have hh := (M.M2_level i ⟨S.charXVal i x, hx⟩).trans (M.M_height_eq i)
  rw [S.X_height i x] at hh
  have hd : H3.dir i ≠ 0 := by unfold H3.dir; split <;> norm_num
  exact mul_left_cancel₀ (mul_ne_zero hd (ne_of_gt (S.Xscale_pos i))) (add_left_cancel hh)
theorem sceneR5F_excludes_positive_N7_segment (M : MiddleR5F S) (i : ℕ)
    (x : S.N7 i) (t : ℝ) (ht : 0 < t) (hdom : (t, x.val) ∈ S.flowDom)
    (hc : x.val ∉ S.critical) : S.flowMap t x.val ∉ S.N7 i := fun hy =>
  (S.flow_strict x.val t hdom ht hc).ne ((M.N7_level i x).trans (M.N7_level i ⟨_, hy⟩).symm)
theorem sceneR5F_blocks_plus_root_hit {M : MiddleR5F S} (Ps : PassR5F S M) (i : ℕ)
    (j : Fin (S.Bcount i)) (k : Fin (S.X3 i)) (s : CompactTriadInterface.Sphere2)
    (z : CoreCassonTarget.OpenAttachingRegion (S.Btree i j)) (hz : (z.2 : ℂ) = 0) :
    (Ps.descending i k s).val ≠ (S.BplusRoot i j z).val := by
  intro hhit; obtain ⟨t, ht⟩ := (M.Battachment i j).root_covers z hz
  have hroot := (M.plus_pushed i j).collar_root t; rw [ht] at hroot
  exact Ps.pass_off_plus_collar i j ⟨(0, t), by simp⟩ k
    ⟨Ps.descending i k s, mem_range_self s, hhit.trans (congrArg Subtype.val hroot).symm⟩
theorem sceneR5F_blocks_minus_root_hit {M : MiddleR5F S} (Ps : PassR5F S M) (i : ℕ)
    (j : Fin (S.Bcount (i + 1))) (k : Fin (S.X3 i)) (s : CompactTriadInterface.Sphere2)
    (z : CoreCassonTarget.OpenAttachingRegion (S.Btree (i + 1) j)) (hz : (z.2 : ℂ) = 0) :
    (Ps.descending i k s).val ≠ (M.BminusRoot i j z).val := by
  intro hhit; obtain ⟨t, ht⟩ := (M.minus_attachment i j).root_covers z hz
  have hroot := (M.minus_pushed i j).collar_root t; rw [ht] at hroot
  exact Ps.pass_off_minus_collar i j ⟨(0, t), by simp⟩ k
    ⟨Ps.descending i k s, mem_range_self s, hhit.trans (congrArg Subtype.val hroot).symm⟩

theorem sceneR5F_blocks_unjoined_Btower (M : MiddleR5F S) (i : ℕ)
    (j : Fin (S.Bcount i))
    (z : CoreCassonTarget.OpenAttachingRegion (S.Btree i j)) (hz : (z.2 : ℂ) = 0) :
    Joined (S.BtargetRoot i j z) (M.Bd i (M.Bpair i j).k (M.Bpair i j).first.x) := by
  let att := M.Battachment i j
  obtain ⟨t, ht⟩ := att.root_covers z hz
  have h0 : att.shadow (0, t) = S.BtargetRoot i j z := by rw [att.shadow_root, ht]
  have h1 : att.shadow (1, 0) = M.Bd i (M.Bpair i j).k (M.Bpair i j).first.x := by
    rw [att.shadow_loop]
    have hd := att.d_half 0
    have hzero : (⟨(0 : unitInterval).val / 2, by constructor <;> norm_num⟩ : unitInterval) = 0 :=
      Subtype.ext (by norm_num)
    rw [hzero] at hd
    exact hd.trans (congrArg (M.Bd i (M.Bpair i j).k) (M.Bpair i j).d_start)
  have hmem : ∀ s : unitInterval, s.val * t.val ∈ unitInterval := fun s =>
    ⟨mul_nonneg s.property.1 t.property.1,
     by nlinarith [s.property.1, s.property.2, t.property.1, t.property.2]⟩
  let seg : Path (0 : unitInterval) t :=
    ⟨⟨fun s => ⟨s.val * t.val, hmem s⟩, (continuous_subtype_val.mul continuous_const).subtype_mk hmem⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let g1 : Path ((0 : unitInterval), t) ((0 : unitInterval), (0 : unitInterval)) :=
    (Path.refl (0 : unitInterval)).prod seg.symm
  let g2 : Path ((0 : unitInterval), (0 : unitInterval)) ((1 : unitInterval), (0 : unitInterval)) :=
    ⟨⟨fun s => (s, 0), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  rw [← h0, ← h1]
  exact Joined.trans ⟨g1.map att.shadow.continuous⟩ ⟨g2.map att.shadow.continuous⟩

theorem sceneR5F_blocks_covered_M2_component {M : MiddleR5F S} (Ps : PassR5F S M)
    (i : ℕ) (y : S.M2 i) :
    ∃ x : S.M2 i, Joined x y ∧ (∀ k, x ∉ range (Ps.descending i k)) ∧ (∀ α, x ∉ S.augA i α) := by
  obtain ⟨x, ⟨γ⟩⟩ := (Ps.pass_negligible i).1 ⟨y, trivial⟩
  have hj : Joined x.val y :=
    ⟨⟨⟨fun t => (γ t).val, continuous_subtype_val.comp γ.continuous⟩,
      congrArg Subtype.val γ.source, congrArg Subtype.val γ.target⟩⟩
  exact ⟨x.val, hj, fun k hk => x.property (Or.inl ⟨k, hk⟩),
    fun α hα => x.property (Or.inr ⟨α, hα⟩)⟩

theorem sceneR5F_nonsingular_of_ident (p : PackageR5F S) (i : ℕ) :
    Bijective (S.unverifiedMap i) := by
  have he : (S.unverifiedMap i : (Fin (S.X3 i) → ℤ) → _) =
      (fun (w : Fin (S.X2 i) ⊕ (Fin (S.B2 i) ⊕ Fin (S.B3 (i + 1))) → ℤ) (α : S.AIndex i) =>
        w (p.middle.aIndexEquiv i α)) ∘ S.cellularBoundary i :=
    funext fun v => funext fun α => p.ident i v α
  rw [he]
  exact (bijective_precomp (p.middle.aIndexEquiv i)).comp (S.excision i)

theorem sceneR5F_framing_gauge_extension (p : PackageR5F S) :
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (p.towers.minusSourceFraming i j).read.seamGauge
      (p.towers.minusSourceFraming i j).read.outerGauge) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (p.towers.minusTargetFraming i j).read.seamGauge
      (p.towers.minusTargetFraming i j).read.outerGauge) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (p.towers.Xframing i j).read.seamGauge
      (p.towers.Xframing i j).read.outerGauge) :=
  ⟨fun i j => ((p.towers.minusSourceFraming i j).read.defect_zero_iff_extension).mp
      (p.towers.minusSourceFraming i j).defect_zero,
   fun i j => ((p.towers.minusTargetFraming i j).read.defect_zero_iff_extension).mp
      (p.towers.minusTargetFraming i j).defect_zero,
   fun i j => ((p.towers.Xframing i j).read.defect_zero_iff_extension).mp
      (p.towers.Xframing i j).defect_zero⟩

theorem sceneR5F_blocks_offTower_frames (p : PackageR5F S) :
    (∀ i j, range (p.middle.BplusCollar i j).frame ⊆ S.BplusCarrier i j) ∧
    (∀ i j, range (p.middle.BminusCollar i j).frame ⊆ p.middle.BminusCarrier i j) ∧
    (∀ i j, range (p.towers.Xcollar i j).frame ⊆ p.towers.XtowerCarrier i j) :=
  ⟨fun i j => (p.middle.BplusCollar i j).frame_in_tower,
   fun i j => (p.middle.BminusCollar i j).frame_in_tower,
   fun i j => (p.towers.Xcollar i j).frame_in_tower⟩

end SceneChecks

/-! ## 2. Anchored `CanonicalPackageR5F I T` obstruction & exclusion theorems -/
section AnchoredChecks

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  {I : AnchoredH3Input seed labels} {T : RawMiddle I.read.blueprint.core}

/-- Point 1 obstruction (X-side twin of `H345.R4.live_empty_at_nonconstant_characteristic`):
under `FlowExportR3` + `H3dCertificateR3`, an active B-plus slot in chunk `i` forces
constant canonical height on fixed characteristic X-middle marks as well. -/
theorem active_B_Xcharacteristic_height_constant (p : PackageAtR5 I T) (i : ℕ)
    (j : Fin (T.Bconstructed i).count)
    (b₁ b₂ : (I.read.blueprint.Xexport i).canonical.spaces.B)
    (hu₁ : b₁ ∈ (I.read.blueprint.Xexport i).canonical.triad.filtration.middleFaces.upper)
    (hs₁ : (I.read.blueprint.Xexport i).canonical.triad.filtration.threeLayer.inclusion b₁ ∈
      (I.read.blueprint.Xexport i).canonical.handleSupport)
    (hu₂ : b₂ ∈ (I.read.blueprint.Xexport i).canonical.triad.filtration.middleFaces.upper)
    (hs₂ : (I.read.blueprint.Xexport i).canonical.triad.filtration.threeLayer.inclusion b₂ ∈
      (I.read.blueprint.Xexport i).canonical.handleSupport) :
    (I.read.blueprint.Xexport i).canonical.triad.regular.height
      ((I.read.blueprint.Xexport i).canonical.triad.filtration.threeLayer.inclusion b₁) =
    (I.read.blueprint.Xexport i).canonical.triad.regular.height
      ((I.read.blueprint.Xexport i).canonical.triad.filtration.threeLayer.inclusion b₂) := by
  let E := I.read.blueprint.Xexport i
  have hm (b : E.canonical.spaces.B)
      (hu : b ∈ E.canonical.triad.filtration.middleFaces.upper)
      (hs : E.canonical.triad.filtration.threeLayer.inclusion b ∈ E.canonical.handleSupport) :
      E.canonical.final (E.canonical.triad.filtration.threeLayer.inclusion b) ∈ T.BthreadLevel i := by
    rw [(p.middle.a.xsys i).thread_level]
    have hmid : E.canonical.final (E.canonical.triad.filtration.threeLayer.inclusion b) ∈
        (I.read.blueprint.core.raw.Xhandles i).middle := by
      rw [show (I.read.blueprint.core.raw.Xhandles i).middle = E.equivalence.middleLevel from E.middle_eq]
      exact ⟨_, ⟨b, hu, rfl⟩, E.equivalence.push_fixed 1 _ hs⟩
    rw [← p.middle.a.slabs.M1_middle i] at hmid
    exact hmid.1
  have hh := active_B_source_is_level p i j ⟨_, hm b₁ hu₁ hs₁⟩ ⟨_, hm b₂ hu₂ hs₂⟩
  change I.draft.flow.flow.height (E.canonical.final _) =
    I.draft.flow.flow.height (E.canonical.final _) at hh
  rw [I.draft.flow.X_height i _, I.draft.flow.X_height i _] at hh
  have hd : H3.dir i ≠ 0 := by unfold H3.dir; split <;> norm_num
  exact mul_left_cancel₀ (mul_ne_zero hd (ne_of_gt (I.draft.flow.Xscale_pos i)))
    (add_left_cancel hh)

/-- Point 1 repair check: any `CanonicalMiddleR5F I T` forces `H2CharacteristicHeightNorm`
on BOTH `Bexport` and `Xexport`, blocking `live_empty_at_nonconstant_characteristic` and
its X-side twin. -/
theorem r5f_implies_h2CharacteristicHeightNorm (M : CanonicalMiddleR5F I T) :
    H2CharacteristicHeightNorm I.read.blueprint where
  B_char_norm i b hu hs := by
    let E := I.read.blueprint.Bexport i
    have hn : E.canonical.final (E.canonical.triad.filtration.threeLayer.inclusion b) ∈ T.N i 7 := by
      apply T.Bmiddle_in i
      rw [show (I.read.blueprint.core.raw.Bhandles i).middle = E.equivalence.middleLevel from E.middle_eq]
      exact ⟨_, ⟨b, hu, rfl⟩, E.equivalence.push_fixed 1 _ hs⟩
    have hh := (M.N7_level i ⟨_, hn⟩).trans (M.N7_height_eq i)
    rw [I.draft.flow.B_height i _] at hh
    have hd : H3.dir i ≠ 0 := by unfold H3.dir; split <;> norm_num
    exact mul_left_cancel₀ (mul_ne_zero hd (ne_of_gt (I.draft.flow.Bscale_pos i)))
      (add_left_cancel hh)
  X_char_norm i b hu hs := by
    let E := I.read.blueprint.Xexport i
    have hm : E.canonical.final (E.canonical.triad.filtration.threeLayer.inclusion b) ∈ T.M2 i := by
      apply T.M1inM2 i
      have hmid : E.canonical.final (E.canonical.triad.filtration.threeLayer.inclusion b) ∈
          (I.read.blueprint.core.raw.Xhandles i).middle := by
        rw [show (I.read.blueprint.core.raw.Xhandles i).middle = E.equivalence.middleLevel from E.middle_eq]
        exact ⟨_, ⟨b, hu, rfl⟩, E.equivalence.push_fixed 1 _ hs⟩
      rw [← M.a.slabs.M1_middle i] at hmid
      exact hmid.1
    have hh := (M.M2_level i ⟨_, hm⟩).trans (M.M_height_eq i)
    rw [I.draft.flow.X_height i _] at hh
    have hd : H3.dir i ≠ 0 := by unfold H3.dir; split <;> norm_num
    exact mul_left_cancel₀ (mul_ne_zero hd (ne_of_gt (I.draft.flow.Xscale_pos i)))
      (add_left_cancel hh)

theorem r5f_slabCount_ge_five (M : CanonicalMiddleR5F I T) :
    5 ≤ I.read.blueprint.core.raw.slabCount := finalR5_slabCount_ge_five M.toR5
theorem r5f_short_slab_empty (h : I.read.blueprint.core.raw.slabCount < 5) :
    IsEmpty (CanonicalMiddleR5F I T) := ⟨fun M => (finalR5_short_slab_empty h).false M.toR5⟩
theorem r5f_blocks_nonconstant_heights (M : CanonicalMiddleR5F I T) (i : ℕ) :
    (∀ x y : T.N i 7, I.draft.flow.flow.height x.val = I.draft.flow.flow.height y.val) ∧
    (∀ x y : T.M1 i, I.draft.flow.flow.height x.val = I.draft.flow.flow.height y.val) ∧
    (∀ x y : T.M2 i, I.draft.flow.flow.height x.val = I.draft.flow.flow.height y.val) :=
  r5_blocks_nonconstant_heights M.toR5 i
theorem r5f_blocks_plus_root_hit {M : CanonicalMiddleR5F I T} (Ps : CanonicalPassR5F I T M)
    (i : ℕ) (j : Fin (T.Bconstructed i).count)
    (k : Fin (I.read.blueprint.core.raw.Xhandles i).three) (s : CompactTriadInterface.Sphere2)
    (z : CoreCassonTarget.OpenAttachingRegion ((T.Bconstructed i).tree j)) (hz : (z.2 : ℂ) = 0) :
    (Ps.N.descending i k s).val ≠
      ((T.Bthread i j).e (ThreadingContract.rootOpenIn ((T.Bconstructed i).tree j) z)).val :=
  r5_blocks_plus_root_hit Ps.toR5 i j k s z hz
theorem r5f_blocks_minus_root_hit {M : CanonicalMiddleR5F I T} (Ps : CanonicalPassR5F I T M)
    (i : ℕ) (j : Fin (T.Bconstructed (i + 1)).count)
    (k : Fin (I.read.blueprint.core.raw.Xhandles i).three) (s : CompactTriadInterface.Sphere2)
    (z : CoreCassonTarget.OpenAttachingRegion ((T.Bconstructed (i + 1)).tree j)) (hz : (z.2 : ℂ) = 0) :
    (Ps.N.descending i k s).val ≠
      ((M.a.minus.thread i j).e (ThreadingContract.rootOpenIn ((T.Bconstructed (i + 1)).tree j) z)).val :=
  r5_blocks_minus_root_hit Ps.toR5 i j k s z hz
theorem r5f_blocks_unjoined_Btower (M : CanonicalMiddleR5F I T) (i : ℕ)
    (j : Fin (T.Bconstructed i).count)
    (z : CoreCassonTarget.OpenAttachingRegion ((T.Bconstructed i).tree j)) (hz : (z.2 : ℂ) = 0) :
    Joined (((T.Bconstructed i).tower j).e
      (ThreadingContract.rootOpenIn ((T.Bconstructed i).tree j) z))
      ((M.a.bsys i).d ((M.a.bsys i).cover.pair j).k ((M.a.bsys i).cover.pair j).first.x) :=
  r5_blocks_unjoined_Btower M.toR5 i j z hz
theorem r5f_blocks_covered_M2_component {M : CanonicalMiddleR5F I T} (Ps : CanonicalPassR5F I T M)
    (i : ℕ) (y : T.M2 i) :
    ∃ x : T.M2 i, Joined x y ∧
      (∀ k, x ∉ range (Ps.N.descending i k)) ∧ (∀ α, x ∉ range (ascending T i α)) :=
  r5_blocks_covered_M2_component Ps.toR5 i y
theorem r5f_excludes_positive_N7_segment (M : CanonicalMiddleR5F I T) (i : ℕ)
    (x : T.N i 7) (t : ℝ) (ht : 0 < t) (hdom : (t, x.val) ∈ I.draft.flow.flow.domain)
    (hc : x.val ∉ criticalSet I.read.blueprint) : I.draft.flow.flow.map t x.val ∉ T.N i 7 :=
  finalR5_excludes_positive_N7_segment M.toR5 i x t ht hdom hc
theorem r5f_old_universal_ident_impossible (M : CanonicalMiddleR5F I T)
    (h : ActiveSuccessorB I T) : ¬ H345.R3.ExportChecks I.draft :=
  finalR5_old_universal_ident_impossible M.toR5 h
theorem r5f_excludes_trapped_kept_a (M : CanonicalMiddleR5F I T)
    (i : ℕ) (j : Fin (I.read.blueprint.core.raw.Bhandles i).two)
    (s : CompactTriadInterface.Sphere2)
    (hoff : ((M.a.bsys i).a j s).val ∉ (M.a.bsys i).dTubes)
    (w : W U) (H : CompleteRegularOrbit I.draft.flow ((M.a.bsys i).a j s).val)
    (hlim : Tendsto (fun t : ℝ => I.draft.flow.flow.map t ((M.a.bsys i).a j s).val) atTop (nhds w))
    (hcont : ContinuousAt I.draft.flow.flow.height w)
    (hle : I.draft.flow.flow.height w ≤ M.M_height i) : False :=
  finalR5_excludes_trapped_kept_a M.toR5 i j s hoff w H hlim hcont hle
theorem r5f_framing_gauge_extension (p : CanonicalPackageR5F I T) :
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (p.towers.minusSourceFraming i j).read.seamGauge
      (p.towers.minusSourceFraming i j).read.outerGauge) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (p.towers.minusTargetFraming i j).read.seamGauge
      (p.towers.minusTargetFraming i j).read.outerGauge) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (p.towers.Xframing i j).read.seamGauge
      (p.towers.Xframing i j).read.outerGauge) :=
  ⟨fun i j => ((p.towers.minusSourceFraming i j).read.defect_zero_iff_extension).mp
      (p.towers.minusSourceFraming i j).defect_zero,
   fun i j => ((p.towers.minusTargetFraming i j).read.defect_zero_iff_extension).mp
      (p.towers.minusTargetFraming i j).defect_zero,
   fun i j => ((p.towers.Xframing i j).read.defect_zero_iff_extension).mp
      (p.towers.Xframing i j).defect_zero⟩
theorem r5f_source_frames_in_tower (p : CanonicalPackageR5F I T) :
    (∀ i j, range (p.middle.BsourceFrame i j).framed.frame ⊆
      range (p.middle.BsourceFrame i j).framed.tower.e) ∧
    (∀ i j, range (p.middle.minusRequest i j).sourceFrame.framed.frame ⊆
      range (p.middle.minusRequest i j).sourceFrame.framed.tower.e) ∧
    (∀ i j, range (p.towers.X.sourceFrame i j).framed.frame ⊆
      range (p.towers.X.sourceFrame i j).framed.tower.e) :=
  ⟨fun i j => (p.middle.Bsource_collar i j).frame_in_tower,
   fun i j => (p.middle.minusSource_collar i j).frame_in_tower,
   fun i j => (p.towers.Xsource_collar i j).frame_in_tower⟩
end AnchoredChecks
#print axioms sceneR5F_blocks_nonconstant_characteristic_B
#print axioms sceneR5F_blocks_nonconstant_characteristic_X
#print axioms sceneR5F_framing_gauge_extension
#print axioms active_B_Xcharacteristic_height_constant
#print axioms r5f_implies_h2CharacteristicHeightNorm
#print axioms r5f_framing_gauge_extension
#print axioms r5f_source_frames_in_tower
end Poincare4D.H3Y
