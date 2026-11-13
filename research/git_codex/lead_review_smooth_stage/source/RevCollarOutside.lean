import SmoothStageTargets
import SmoothStageSanity
import SeamChart
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SmoothStageLead.Rev
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree
open PlacementContractR3 (Stage blockIn)
local notation "IC" => CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph

def stageToComplement (T : LevelTree) (m : ℕ) (x : Stage T m) :
    InfiniteCorrected.Complement T :=
  ⟨x.val, by
    obtain ⟨d, hx⟩ := mem_iUnion.mp x.property
    obtain ⟨v, p, hp⟩ := mem_iUnion.mp hx
    rw [← hp]
    exact InfiniteCorrected.block_not_mem_limit T d.val v p⟩

theorem lift_open {S : Type*} [TopologicalSpace S] (T : LevelTree) (m : ℕ)
    (f : S → InfiniteCorrected.Complement T) (hf : IsOpenEmbedding f)
    (hm : ∀ q, (f q).val ∈ PlacementContractR3.stageSet T m) :
    IsOpenEmbedding (fun q => (⟨(f q).val, hm q⟩ : Stage T m)) := by
  let F : S → Stage T m := fun q => ⟨(f q).val, hm q⟩
  have hc : Continuous (stageToComplement T m) := continuous_subtype_val.subtype_mk _
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (continuous_subtype_val.comp hf.continuous).subtype_mk _
  · intro x y h
    apply hf.injective
    exact Subtype.ext (congrArg (fun z : Stage T m => z.val) h)
  · intro U hU
    have he : F '' U = stageToComplement T m ⁻¹' (f '' U) := by
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, he⟩
        exact ⟨q, hq, Subtype.ext (congrArg (fun z : InfiniteCorrected.Complement T => z.val) he)⟩
    change IsOpen (F '' U)
    rw [he]
    exact (hf.isOpenMap U hU).preimage hc

def outsideSeam : SeamIndex unaryTree 2 where
  d := 1
  hd := by decide
  w := ⟨0, by decide⟩

/-- The actual Stage-valued outside arc: open embedding, literal parent and child maps,
    and the exact frozen zero-depth trace. No base or full rim collar is asserted. -/
theorem outside_arc :
    ∃ ε : ℝ, 0 < ε ∧ ε < outsideSeam.delta ∧
      ∃ Γ : ThreeStageSmoothAtlas.seamSrc outsideSeam.delta ε → Stage unaryTree 2,
        IsOpenEmbedding Γ ∧
        (∀ q : ThreeStageSmoothAtlas.seamSrc outsideSeam.delta ε, (q.val).1.im < 0 →
          ∃ h : ThreeStageSmoothAtlas.parentCoord (unaryTree.sign 1 outsideSeam.parent)
              outsideSeam.port q ∈ FiniteNormalGerms.outsideSource 1,
            Γ q = blockIn unaryTree 2 1 (by decide) outsideSeam.parent
              (FiniteNormalGerms.outsideChart (unaryTree.sign 1 outsideSeam.parent) ⟨_, h⟩)) ∧
        (∀ q : ThreeStageSmoothAtlas.seamSrc outsideSeam.delta ε, 0 < (q.val).1.im →
          ∃ h : childCoord outsideSeam.count outsideSeam.twist outsideSeam.delta q ∈
              ThreeStageSmoothAtlas.blockSrc (none : Option (FiniteKinkPorts.Label outsideSeam.count)),
            Γ q = stageBlockMap unaryTree 2 2 (by decide) outsideSeam.w none ⟨_, h⟩) ∧
        (∀ q : ThreeStageSmoothAtlas.seamSrc outsideSeam.delta ε, (q.val).1.im = 0 →
          ∃ a : FiniteKinkPorts.OuterTorus outsideSeam.count,
            a.1 = (FiniteOuterCoordinates.circleCoordinate outsideSeam.count).symm
                (((q.val).1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
            (a.2 : ℂ) = (GlobalSelfPlumbing.normalRadius / outsideSeam.delta) • (q.val).2 ∧
            Γ q = outsideSeam.childMark a) := by
  obtain ⟨ε, hε, Ψ, hΨ, -, hp, hc, hs, -⟩ :=
    ThreeStageSmoothAtlas.outsideArcSeamChart_holds unaryTree outsideSeam.w
  let ε' := min ε (outsideSeam.delta / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos outsideSeam.delta_pos)
  have hlt : ε' < outsideSeam.delta :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self outsideSeam.delta_pos)
  have hsub : ThreeStageSmoothAtlas.seamSrc outsideSeam.delta ε' ⊆
      ThreeStageSmoothAtlas.seamSrc (ThreeStageSmoothAtlas.seamDelta unaryTree outsideSeam.w) ε := by
    intro q hq
    exact ⟨hq.1, hq.2.1, lt_of_lt_of_le hq.2.2.1 (min_le_left _ _), hq.2.2.2⟩
  let inc := Set.inclusion hsub
  have hi : IsOpenEmbedding inc :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_inclusion hsub)
      (Set.inclusion_injective hsub)
      ((ThreeStageSmoothAtlas.isOpen_seamSrc _ _).isOpenMap_inclusion hsub)
  let f := (IC unaryTree) ∘ Ψ ∘ inc
  have hf : IsOpenEmbedding f := (IC unaryTree).isOpenEmbedding.comp (hΨ.comp hi)
  have hm : ∀ q, (f q).val ∈ PlacementContractR3.stageSet unaryTree 2 := by
    intro q
    by_cases hn : (q.val).1.im < 0
    · obtain ⟨h, he⟩ := hp (inc q) hn
      simp only [f, Function.comp_apply, he, InfiniteCorrected.homeomorph_block]
      exact mem_iUnion.mpr ⟨⟨1, by decide⟩, mem_iUnion.mpr ⟨outsideSeam.parent, _, rfl⟩⟩
    · by_cases hpos : 0 < (q.val).1.im
      · obtain ⟨h, he⟩ := hc (inc q) hpos
        simp only [f, Function.comp_apply, he, InfiniteCorrected.homeomorph_block]
        exact mem_iUnion.mpr ⟨⟨2, by decide⟩, mem_iUnion.mpr ⟨outsideSeam.w, _, rfl⟩⟩
      · obtain ⟨a, -, -, he⟩ := hs (inc q) (by linarith)
        simp only [f, Function.comp_apply, he, InfiniteCorrected.homeomorph_block]
        exact mem_iUnion.mpr ⟨⟨2, by decide⟩, mem_iUnion.mpr ⟨outsideSeam.w, _, rfl⟩⟩
  let Γ : ThreeStageSmoothAtlas.seamSrc outsideSeam.delta ε' → Stage unaryTree 2 :=
    fun q => ⟨(f q).val, hm q⟩
  refine ⟨ε', hε', hlt, Γ, lift_open unaryTree 2 f hf hm, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨h, he⟩ := hp (inc q) hq
    refine ⟨h, Subtype.ext ?_⟩
    change ((IC unaryTree) (Ψ (inc q))).val = _
    rw [he]
    rfl
  · intro q hq
    obtain ⟨h, he⟩ := hc (inc q) hq
    refine ⟨h, Subtype.ext ?_⟩
    change ((IC unaryTree) (Ψ (inc q))).val = _
    rw [he]
    rfl
  · intro q hq
    obtain ⟨a, ha, hn, he⟩ := hs (inc q) hq
    refine ⟨a, ha, hn, Subtype.ext ?_⟩
    change ((IC unaryTree) (Ψ (inc q))).val = _
    rw [he]
    rfl
theorem outside_arc_domain_nonempty (ε : ℝ) (hε : 0 < ε) :
    (ThreeStageSmoothAtlas.seamSrc outsideSeam.delta ε).Nonempty := by
  refine ⟨((3/4 : ℂ), 0), ?_⟩
  change (1/2 : ℝ) < (3/4 : ℂ).re ∧ (3/4 : ℂ).re < 1 ∧
    |(3/4 : ℂ).im| < ε ∧ ‖(0 : ℂ)‖ < outsideSeam.delta
  norm_num
  exact ⟨hε, outsideSeam.delta_pos⟩

theorem exact_child_formula (n : ℕ) (tw : ℤ) (δ : ℝ) (q : ℂ × ℂ) :
    childCoord n tw δ q = ThreeStageSmoothAtlas.childCoord n tw δ q := rfl

#print axioms outside_arc_domain_nonempty
#print axioms exact_child_formula
#print axioms outside_arc
end Poincare4D.SmoothStageLead.Rev
