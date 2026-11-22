import B7ASpines
import B7BSeamCollarCompression

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
namespace Poincare4D.B7A

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open PlacementContractR3 (Stage blockIn)
open PlacementContract (ActualCore negativeFace PositiveBoundary)
open GlobalSelfPlumbing (normalRadius)
open SmoothStageLead SmoothStageLead.SeamCompression
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
open BlockSpineConstruction (outside_core_iff core_edge candidate_product_negative_iff)

variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m} {h : ℝ}

/-- The actual closed compression strip lies in the original collar model. -/
theorem protectedStrip_subset_model (C : SeamCollar B s) (hh : h < C.ε) :
    strip s.delta h ⊆ seamModel s.delta C.ε := by
  rintro q ⟨ht, hq, hz⟩
  exact ⟨(abs_of_nonneg ht).symm ▸ hq.trans_lt hh,
    hz.trans_lt (lt_add_of_pos_right _ C.ε_pos), Or.inr hz⟩

/-- The closed child strip, including its depth-zero rim, lies in the actual child block. -/
theorem strip_mem_child_block (C : SeamCollar B s) (hh : h < C.ε)
    {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    C.Γ q ∈ range (blockIn T m (s.d + 1) s.hd s.w) := by
  have hm := protectedStrip_subset_model C hh hq
  rcases lt_or_eq_of_le hq.1 with ht | ht
  · obtain ⟨o, _, he⟩ := C.child q hm ht
    exact ⟨_, he.symm⟩
  · obtain ⟨a, _, _, he⟩ := C.seam q hm ht.symm hq.2.2
    exact ⟨FiniteCorrectedOuterMark.correctedMark (T.sign (s.d + 1) s.w) a, he.symm⟩

/-- Every lift in the actual closed strip of a point of the child core has zero normal. -/
theorem strip_child_core_normal_zero (C : SeamCollar B s) (hh : h < C.ε)
    {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    (hc : C.Γ q ∈ coreRange T m (s.d + 1) s.hd s.w) : q.2 = 0 := by
  have hm := protectedStrip_subset_model C hh hq
  let sign := T.sign (s.d + 1) s.w
  let I := blockIn T m (s.d + 1) s.hd s.w
  have hi : Function.Injective I := SmoothStageLead.blockIn_injective _ _ _ _ _
  have hr : 0 < normalRadius / s.delta := div_pos (by norm_num [normalRadius])
    (C.ε_pos.trans C.ε_lt)
  obtain ⟨p, hp⟩ := hc
  change I (FiniteKinkCore.coreDisk sign p) = C.Γ q at hp
  rcases lt_or_eq_of_le hq.1 with ht | ht
  · obtain ⟨o, ho, he⟩ := C.child q hm ht
    have he' : I (FiniteKinkPlumbing.outsideInclusion sign o) = C.Γ q := he.symm
    have H : FiniteKinkPlumbing.outsideInclusion sign o ∈ ActualCore sign :=
      ⟨p, hi (hp.trans he'.symm)⟩
    have hn := (outside_core_iff sign o).mp H
    have hmul : eArg q.1.re ^ s.twist * ((normalRadius / s.delta) • q.2) = 0 :=
      (congrArg Prod.snd ho).symm.trans hn
    have ha : eArg q.1.re ≠ 0 := by simp [eArg, Circle.coe_exp, Complex.exp_ne_zero]
    exact (smul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (zpow_ne_zero _ ha))).resolve_left hr.ne'
  · obtain ⟨a, _, ha, he⟩ := C.seam q hm ht.symm hq.2.2
    have he' : I (FiniteCorrectedOuterMark.correctedMark sign a) = C.Γ q := he.symm
    have hmark : FiniteKinkCore.coreDisk sign p = FiniteCorrectedOuterMark.correctedMark sign a :=
      hi (hp.trans he'.symm)
    obtain ⟨z, hz⟩ := (core_edge sign ⟨FiniteKinkCore.coreDisk sign p, mem_range_self p⟩).mp
      (show FiniteKinkCore.coreDisk sign p ∈ negativeFace sign from ⟨a, hmark.symm⟩)
    have ha0 : (z, GlobalPlumbingCore.normalZero) = a :=
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark sign).injective (hz.trans hmark)
    have hn : (a.2 : ℂ) = 0 := (congrArg (fun t : FiniteKinkPorts.OuterTorus s.count =>
      (t.2 : ℂ)) ha0).symm
    exact (smul_eq_zero.mp (ha.symm.trans hn)).resolve_left hr.ne'

/-- The local connecting cylinder stays off the original negative face. -/
theorem localConnecting_not_negative {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (c : ℕ)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius c) × unitInterval) :
    localConnecting sign k c z ∉ negativeFace sign := by
  intro hz
  let a : PositiveBoundary sign :=
    ⟨CoreFramedTubeBridge.explicitAttachMap sign (fun _ => c) k (z.1, GlobalPlumbingCore.normalZero),
      explicit_positive sign (fun _ => c) k (z.1, GlobalPlumbingCore.normalZero)⟩
  have hneg := (candidate_product_negative_iff sign a z.2).mp hz
  exact FiniteSpinesAssembly.actualMap_not_negative sign _ hneg

/-- All outgoing cylinders in the actual child block of the seam. -/
def seamChildCylinders (s : SeamIndex T m) : Set (Stage T m) :=
  ⋃ k : Fin s.count, cylinderRange T m (s.d + 1) s.hd ⟨s.w, k⟩

theorem isCompact_seamChildCylinders (s : SeamIndex T m) : IsCompact (seamChildCylinders s) := by
  unfold seamChildCylinders
  apply isCompact_iUnion
  intro k
  exact isCompact_range ((blockIn T m (s.d + 1) s.hd s.w).comp
    (localConnecting _ k (childCount T (s.d + 1) ⟨s.w, k⟩))).continuous

/-- No outgoing cylinder in the child meets the closed incoming seam. -/
theorem disjoint_seamChildCylinders_closedSeam (s : SeamIndex T m) :
    Disjoint (seamChildCylinders s) (closedSeam T m s) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨k, z, hz⟩ := mem_iUnion.mp hx
  obtain ⟨a, ha⟩ := hx'
  let sign := T.sign (s.d + 1) s.w
  have he : localConnecting sign k (childCount T (s.d + 1) ⟨s.w, k⟩) z =
      FiniteCorrectedOuterMark.correctedMark sign a :=
    SmoothStageLead.blockIn_injective T m (s.d + 1) s.hd s.w (hz.trans ha.symm)
  exact localConnecting_not_negative sign k _ z ⟨a, he.symm⟩

/-- An upper block meeting any point of the closed strip is the designated child block. -/
theorem upper_block_eq_child_of_mem_strip (C : SeamCollar B s) (hh : h < C.ε)
    {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) {d : ℕ} (hd : d ≤ m)
    (htop : s.d + 1 ≤ d) (v : Vertex T d)
    (hv : C.Γ q ∈ range (blockIn T m d hd v)) :
    (⟨d, v⟩ : Index T) = ⟨s.d + 1, s.w⟩ := by
  obtain ⟨p, hp⟩ := hv
  obtain ⟨b, hb⟩ := strip_mem_child_block C hh hq
  by_cases he : d = s.d + 1
  · subst d
    have hw := SSLeafCarrier.same_level_vertex T (congrArg Subtype.val (hp.trans hb.symm))
    subst v
    rfl
  · have hne : (⟨s.d + 1, s.w⟩ : Index T) ≠ ⟨d, v⟩ := by
      intro e
      exact he (congrArg Sigma.fst e).symm
    have heq : blockIn T m (s.d + 1) s.hd s.w b = blockIn T m d hd v p :=
      hb.trans hp.symm
    have hseam : C.Γ q ∈ seamLocus T m := hb ▸
      SSLeafCarrier.block_meet_seam T m s.hd hd s.w v b p hne heq
    have hm := protectedStrip_subset_model C hh hq
    have hzero := (C.off_seams q hm hseam).1
    obtain ⟨x, hx⟩ := C.parent q hm hzero.le
    have hlevel : nodeBlock T d v p ∈ levelSet T d :=
      mem_iUnion.mpr ⟨v, _, rfl⟩
    have hparent : nodeBlock T s.d s.parent x = nodeBlock T d v p :=
      congrArg Subtype.val (hx.trans hp.symm)
    exact ((block_not_mem_two_levels T s.d s.parent x)
      (hparent ▸ antitone_levelSet T (by omega : s.d + 2 ≤ d) hlevel)).elim

end Poincare4D.B7A
