import H3XStatementsR5Final
import H3XMasterR3Audit
import H3XTrappedMiddle

/-! Exact exclusion tests on the merged selected contract. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5PortBridge H3 H345

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  {I : AnchoredH3Input seed labels} {T : RawMiddle I.read.blueprint.core}

theorem no_raw_slabLevels_under_five {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintCore E}
    (T₀ : RawMiddle B) (h : B.raw.slabCount < 5) : IsEmpty (SlabLevelsR2 T₀) := by
  refine ⟨fun L => (not_le_of_gt h) ?_⟩
  simpa using Fintype.card_le_of_injective L.slab L.slab_injective

theorem h3a_frozen_false_on_short_layout {R : OriginalRealization U}
    {O : H1Output R} (B : BlueprintR21 O) (Q : JointExportR4 B)
    (h : B.raw.slabCount < 5) : ¬ H3aTargetR4 B Q := by
  rintro ⟨T₀,a,_⟩
  exact (no_raw_slabLevels_under_five T₀ h).false a.slabs

theorem finalR5_slabCount_ge_five (M : CanonicalMiddleR5 I T) :
    5 ≤ I.read.blueprint.core.raw.slabCount := by
  simpa using Fintype.card_le_of_injective M.a.slabs.slab M.a.slabs.slab_injective

theorem anchored_slabCount_six (I : AnchoredH3Input seed labels) :
    I.read.blueprint.core.raw.slabCount = 6 := rfl

theorem finalR5_short_slab_empty (h : I.read.blueprint.core.raw.slabCount < 5) :
    IsEmpty (CanonicalMiddleR5 I T) :=
  ⟨fun M => (not_le_of_gt h) (finalR5_slabCount_ge_five M)⟩

theorem h2Frame_lower_connected_iff (I : AnchoredH3Input seed labels) :
    H2LowerConnectedLeaf I ↔
      ∀ i, PathConnectedSpace ((I.read.frame.layout.X i).lower : Set (W U)) := Iff.rfl

theorem r5_blocks_nonconstant_heights
    (M : CanonicalMiddleR5 I T) (i : ℕ) :
    (∀ x y : T.N i 7, I.draft.flow.flow.height x.val = I.draft.flow.flow.height y.val) ∧
    (∀ x y : T.M1 i, I.draft.flow.flow.height x.val = I.draft.flow.flow.height y.val) ∧
    (∀ x y : T.M2 i, I.draft.flow.flow.height x.val = I.draft.flow.flow.height y.val) :=
  ⟨fun x y => (M.N7_level i x).trans (M.N7_level i y).symm,
   fun x y => (M.M1_level i x).trans (M.M1_level i y).symm,
   fun x y => (M.M2_level i x).trans (M.M2_level i y).symm⟩

theorem r5_blocks_plus_root_hit
    {M : CanonicalMiddleR5 I T} (Ps : CanonicalPassR5 I T M)
    (i : ℕ) (j : Fin (T.Bconstructed i).count) (k : Fin (I.read.blueprint.core.raw.Xhandles i).three) (s : Sphere2)
    (z : CoreCassonTarget.OpenAttachingRegion ((T.Bconstructed i).tree j)) (hz : (z.2 : ℂ) = 0) :
    (Ps.N.descending i k s).val ≠
      ((T.Bthread i j).e (ThreadingContract.rootOpenIn ((T.Bconstructed i).tree j) z)).val := by
  intro hhit
  obtain ⟨t, ht⟩ := (M.Battachment i j).root_covers z hz
  have hroot := (M.plus_pushed i j).collar_root t; rw [ht] at hroot
  exact Ps.pass_off_plus_collar i j ⟨(0, t), by simp⟩ k
    ⟨Ps.N.descending i k s, mem_range_self s, hhit.trans (congrArg Subtype.val hroot).symm⟩

theorem r5_blocks_minus_root_hit
    {M : CanonicalMiddleR5 I T} (Ps : CanonicalPassR5 I T M)
    (i : ℕ) (j : Fin (T.Bconstructed (i+1)).count) (k : Fin (I.read.blueprint.core.raw.Xhandles i).three) (s : Sphere2)
    (z : CoreCassonTarget.OpenAttachingRegion ((T.Bconstructed (i+1)).tree j)) (hz : (z.2 : ℂ) = 0) :
    (Ps.N.descending i k s).val ≠
      ((M.a.minus.thread i j).e (ThreadingContract.rootOpenIn ((T.Bconstructed (i+1)).tree j) z)).val := by
  intro hhit
  obtain ⟨t, ht⟩ := (M.minus_attachment i j).root_covers z hz
  have hroot := (M.minus_pushed i j).collar_root t; rw [ht] at hroot
  exact Ps.pass_off_minus_collar i j ⟨(0, t), by simp⟩ k
    ⟨Ps.N.descending i k s, mem_range_self s, hhit.trans (congrArg Subtype.val hroot).symm⟩

theorem r5_blocks_unjoined_Btower
    (M : CanonicalMiddleR5 I T) (i : ℕ) (j : Fin (T.Bconstructed i).count)
    (z : CoreCassonTarget.OpenAttachingRegion ((T.Bconstructed i).tree j)) (hz : (z.2 : ℂ) = 0) :
    Joined (((T.Bconstructed i).tower j).e
      (ThreadingContract.rootOpenIn ((T.Bconstructed i).tree j) z))
      ((M.a.bsys i).d ((M.a.bsys i).cover.pair j).k ((M.a.bsys i).cover.pair j).first.x) := by
  let att := M.Battachment i j
  obtain ⟨t, ht⟩ := att.root_covers z hz
  have h0 : att.shadow (0, t) = ((T.Bconstructed i).tower j).e
      (ThreadingContract.rootOpenIn ((T.Bconstructed i).tree j) z) := by
    rw [att.shadow_root, M.Btarget, ht]
  have h1 : att.shadow (1, 0) =
      (M.a.bsys i).d ((M.a.bsys i).cover.pair j).k ((M.a.bsys i).cover.pair j).first.x := by
    rw [att.shadow_loop]
    have hd := att.d_half 0
    have hzero : (⟨(0 : unitInterval).val / 2, by constructor <;> norm_num⟩ : unitInterval) = 0 :=
      Subtype.ext (by norm_num)
    rw [hzero] at hd
    exact hd.trans (congrArg ((M.a.bsys i).d ((M.a.bsys i).cover.pair j).k)
      ((M.a.bsys i).cover.pair j).d_start)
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

theorem r5_blocks_covered_M2_component
    {M : CanonicalMiddleR5 I T} (Ps : CanonicalPassR5 I T M) (i : ℕ) (y : T.M2 i) :
    ∃ x : T.M2 i, Joined x y ∧
      (∀ k, x ∉ range (Ps.N.descending i k)) ∧ (∀ α, x ∉ range (ascending T i α)) := by
  obtain ⟨x, ⟨γ⟩⟩ := (Ps.pass_negligible i).1 ⟨y, trivial⟩
  have hj : Joined x.val y :=
    ⟨⟨⟨fun t => (γ t).val, continuous_subtype_val.comp γ.continuous⟩,
      congrArg Subtype.val γ.source, congrArg Subtype.val γ.target⟩⟩
  exact ⟨x.val, hj, fun k hk => x.property (Or.inl ⟨k, hk⟩),
    fun α hα => x.property (Or.inr ⟨α, hα⟩)⟩


theorem finalR5_excludes_positive_N7_segment (M : CanonicalMiddleR5 I T) (i : ℕ)
    (x : T.N i 7) (t : ℝ) (ht : 0 < t)
    (hdomain : (t,x.val) ∈ I.draft.flow.flow.domain)
    (hc : x.val ∉ criticalSet I.read.blueprint) :
    I.draft.flow.flow.map t x.val ∉ T.N i 7 := by
  intro hy
  exact (I.draft.flow.strict x.val t hdomain ht hc).ne
    ((M.N7_level i x).trans (M.N7_level i ⟨_, hy⟩).symm)

theorem finalR5_old_universal_ident_impossible (M : CanonicalMiddleR5 I T)
    (h : ActiveSuccessorB I T) : ¬ H345.R3.ExportChecks I.draft := by
  rintro checks
  obtain ⟨i,hi⟩ := h
  let j : Fin (T.Bconstructed (i+1)).count := ⟨0,hi⟩
  let k := ((M.a.bsys (i+1)).cover.pair j).k
  exact (no_K_column_R3 I.read I.draft checks M.a M.provenance i).false
    (.inr ((M.a.ksrc (i+1)).minusIndex.symm k))

theorem finalR5_excludes_trapped_kept_a (M : CanonicalMiddleR5 I T)
    (i : ℕ) (j : Fin (I.read.blueprint.core.raw.Bhandles i).two)
    (s : CompactTriadInterface.Sphere2)
    (hoff : ((M.a.bsys i).a j s).val ∉ (M.a.bsys i).dTubes)
    (w : W U) (H : CompleteRegularOrbit I.draft.flow ((M.a.bsys i).a j s).val)
    (hlim : Tendsto (fun t : ℝ => I.draft.flow.flow.map t ((M.a.bsys i).a j s).val)
      atTop (nhds w))
    (hcont : ContinuousAt I.draft.flow.flow.height w)
    (hle : I.draft.flow.flow.height w ≤ M.M1_height i) : False :=
  no_selected_provenance_of_trapped_kept_a M.a i j s hoff w H hlim hcont
    (fun y hy => (M.M1_level i ⟨y,hy⟩).symm ▸ hle) M.provenance

#print axioms no_raw_slabLevels_under_five
#print axioms h3a_frozen_false_on_short_layout
#print axioms finalR5_slabCount_ge_five
#print axioms anchored_slabCount_six
#print axioms finalR5_short_slab_empty
#print axioms h2Frame_lower_connected_iff
#print axioms r5_blocks_nonconstant_heights
#print axioms r5_blocks_plus_root_hit
#print axioms r5_blocks_minus_root_hit
#print axioms r5_blocks_unjoined_Btower
#print axioms r5_blocks_covered_M2_component
#print axioms finalR5_excludes_positive_N7_segment
#print axioms finalR5_old_universal_ident_impossible
#print axioms finalR5_excludes_trapped_kept_a
end Poincare4D.H3X
