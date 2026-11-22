import ActualEndThreeChartPuncture
import ActualEndStandardTubeBasis

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open CassonGeometricControl (End)
open CassonDesignRealization.ArbitraryTree (actualRegions)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignComponents (componentRel)
open ActualDesignComplement (standardEnds)
open ActualStableStage (definingData region_eq)
open ActualOffLimitStage (offLimit q_mem_offLimit_iff)
open CorrectedPresentation (actualRegularLocus definingData_limitSet_eq limitSet_eq)

theorem exists_homotopy_in_simplyConnected_set {Y : Type*} [TopologicalSpace Y]
    {O : Set Y} (hO : IsSimplyConnected O) {x : Y} (γ : Path x x)
    (hγ : ∀ t, γ t ∈ O) : ∃ F : γ.Homotopy (.refl x), ∀ t, F t ∈ O := by
  let : SimplyConnectedSpace O := hO
  let x₀ : O := ⟨x, γ.source ▸ hγ 0⟩
  let γ₀ : Path x₀ x₀ :=
    ⟨⟨fun t => ⟨γ t,hγ t⟩, γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩
  obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic γ₀ (.refl x₀)
  refine ⟨{ toFun := fun t => (G t).val
            continuous_toFun := continuous_subtype_val.comp G.continuous
            map_zero_left := fun t => congrArg Subtype.val (G.apply_zero t)
            map_one_left := fun t => congrArg Subtype.val (G.apply_one t)
            prop' := fun t v hv => congrArg Subtype.val (G.eq_fst t hv) },
    fun t => (G t).property⟩

/-- At the literal branch point, an ambient half-space chart controls
every based loop in a sufficiently deep signed tube neighborhood, with
a homotopy staying in the specified shallower punctured neighborhood. -/
theorem signedFrontier_puncturedLoopControl_of_regularEnd {T : LevelTree}
    (hT : NoTerminalVertices T) (b : End T)
    (hr : (definingData T hT).q ((actualRegions T).branchPoint b) ∈
      actualRegularLocus (definingData T hT)) :
    ∃ a : Parameters, (∀ d, a ∈ signedTube T b d) ∧
      ∀ d, ∃ n, ∀ (x : StandardFrontier T) (γ : Path x x),
        (∀ t, γ t ∈ signedFrontierNeighborhood T b n \
          {Quot.mk (componentRel (standardEnds T)) a}) →
        ∃ H : γ.Homotopy (.refl x), ∀ t, H t ∈ signedFrontierNeighborhood T b d \
          {Quot.mk (componentRel (standardEnds T)) a} := by
  obtain ⟨u,a,hq,_,ha,he⟩ := standardPositiveFrontierHomeomorph_originalBranch hT b
  let z := positiveFrontierPoint hT u
  let e := standardPositiveFrontierHomeomorph hT
  let p := Quot.mk (componentRel (standardEnds T)) a
  have hep : e z = p := he
  have hout : z.val ∉ offLimit hT := by
    change (positiveFrontierPoint hT u).val ∉ offLimit hT
    rw [hq, q_mem_offLimit_iff, definingData_limitSet_eq _ (region_eq hT), limitSet_eq]
    push Not
    exact (actualRegions T).branchFiber_subset_limit b ((actualRegions T).branchPoint_mem b)
  have hrz : z.val ∈ actualRegularLocus (definingData T hT) := hq.symm ▸ hr
  obtain ⟨c,hc⟩ := positiveFrontier_chart_at_regular_end hT z hout hrz
  refine ⟨a,ha,?_⟩
  intro d
  let N := signedFrontierNeighborhood T b d
  have hN : IsOpen N := isOpen_signedFrontierNeighborhood T b d
  have hpN : p ∈ N := mem_signedFrontierNeighborhood ha d
  have hzN : z ∈ e ⁻¹' N := by
    change e z ∈ N
    rw [hep]
    exact hpN
  obtain ⟨V,hV,hzV,hVN,hVsc⟩ := exists_puncturedThreeChartNeighborhood c hc
    (hN.preimage e.continuous) hzN
  have hVim : e '' (V \ {z}) = e '' V \ {p} := by
    ext y
    constructor
    · rintro ⟨v,⟨hv,hvn⟩,rfl⟩
      refine ⟨⟨v,hv,rfl⟩,?_⟩
      intro h
      exact hvn (e.injective (h.trans hep.symm))
    · rintro ⟨⟨v,hv,rfl⟩,hvn⟩
      exact ⟨v,⟨hv,fun hz => hvn ((congrArg e hz).trans hep)⟩,rfl⟩
  have hsc : IsSimplyConnected (e '' V \ {p}) := by
    rw [← hVim]
    exact e.isEmbedding.isSimplyConnected_image.mpr hVsc
  obtain ⟨n,hn⟩ := signedFrontierNeighborhood_cofinal ha (e.isOpenMap _ hV)
    (show p ∈ e '' V from ⟨z,hzV,hep⟩)
  refine ⟨n,?_⟩
  intro x γ hγ
  obtain ⟨H,hH⟩ := exists_homotopy_in_simplyConnected_set hsc γ
    (fun t => ⟨hn (hγ t).1,(hγ t).2⟩)
  refine ⟨H,fun t => ⟨?_,(hH t).2⟩⟩
  obtain ⟨v,hv,hve⟩ := (hH t).1
  exact hve ▸ hVN hv

/-- Persistent essential loops in the actual signed frontier rule out the
original ambient half-space chart. Only the one branch point is punctured. -/
theorem not_regularEnd_of_persistent_frontier_loops {T : LevelTree}
    (hT : NoTerminalVertices T) (b : End T)
    (h : ∀ a : Parameters, (∀ k, a ∈ signedTube T b k) →
      ∃ d, ∀ n, ∃ (x : StandardFrontier T) (γ : Path x x),
        (∀ t, γ t ∈ signedFrontierNeighborhood T b n \
          {Quot.mk (componentRel (standardEnds T)) a}) ∧
        ¬ ∃ H : γ.Homotopy (.refl x), ∀ t, H t ∈ signedFrontierNeighborhood T b d \
          {Quot.mk (componentRel (standardEnds T)) a}) :
    (definingData T hT).q ((actualRegions T).branchPoint b) ∉
      actualRegularLocus (definingData T hT) := by
  intro hr
  obtain ⟨a,ha,hcontract⟩ := signedFrontier_puncturedLoopControl_of_regularEnd hT b hr
  obtain ⟨d,ho⟩ := h a ha
  obtain ⟨n,hn⟩ := hcontract d
  obtain ⟨x,γ,hγ,hpersist⟩ := ho n
  exact hpersist (hn x γ hγ)

end Poincare4D.ActualFrontier
