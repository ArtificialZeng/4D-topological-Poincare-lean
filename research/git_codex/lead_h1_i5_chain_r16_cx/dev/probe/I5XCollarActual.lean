import I5XCollarSideInputs
import I5XActualInputs
import H1FAnchoredRealization

noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff ContinuousMap FundamentalGroupoid

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Prefix one constant mark without changing the normal generation property. -/
def LoopFamily.addConstant {A : Type} [TopologicalSpace A] (G : LoopFamily A) (a : A) :
    LoopFamily A where
  count := G.count + 1
  base := Fin.cases a G.base
  loop := fun i => Fin.cases (Path.refl a) G.loop i
  generates x := by
    refine top_unique ((G.generates x).symm.le.trans (Subgroup.normalClosure_mono ?_))
    rintro _ ⟨i,p,rfl⟩
    exact ⟨i.succ,p,rfl⟩

/-- Compare the opposite orientations used for the two basepath interfaces.
This is the same conjugation computation as in I5XPairedProgram. -/
private theorem collar_reverse_changeBase {A : Type*} [TopologicalSpace A] {x y : A}
    (p : Path x y) (g : FundamentalGroup A x) :
    fundamentalGroupChangeBasepoint p.symm g =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p g := by
  apply CategoryTheory.End.ext
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦p⟧
  let b : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := g.asHom
  change ((Groupoid.inv a ≫ b) ≫ Groupoid.inv (Groupoid.inv a)) = Groupoid.inv a ≫ b ≫ a
  simp [Category.assoc]

theorem LoopFamily.collar_generates {A : Type} [TopologicalSpace A] (G : LoopFamily A) :
    I5C.GeneratesPi1Normal G.base G.loop := by
  intro x
  refine top_unique ((G.generates x).symm.le.trans (Subgroup.normalClosure_mono ?_))
  rintro _ ⟨i, p, rfl⟩
  exact ⟨i, p.symm, (collar_reverse_changeBase p (.fromPath (.mk (G.loop i)))).symm⟩

/-- The first positive protected tail of the anchored realization has a
frontier point. The top side is proper and homeomorphic to Euclidean space. -/
theorem anchored_initial_positive_frontier (R : OriginalRealization U) :
    (frontier (originalTail (H1F.anchoredOriginalRealization R) 4)).Nonempty := by
  let S := H1F.anchoredOriginalRealization R
  have htop : ¬ IsCompact (univ : Set U) := by
    obtain ⟨e⟩ := S.cap_euclidean
    intro h
    have hh := h.image e.continuous
    rw [image_univ,e.surjective.range_eq] at hh
    obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Euclidean4)).mp hh.isBounded
    have hx := mem_ball_zero_iff.mp (hr (mem_univ (EuclideanSpace.single 0 (|r|+1))))
    have hnorm : ‖EuclideanSpace.single (0 : Fin 4) (|r|+1)‖ = |r|+1 := by
      simp [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |r|+1)]
    rw [hnorm] at hx
    linarith [le_abs_self r]
  obtain ⟨u, hu⟩ : ∃ u : U, top (U : Set P) u ∉ S.exhaustion 4 := by
    by_contra! hall
    apply htop
    have h := S.top_proper.isCompact_preimage (S.exhaustion.isCompact 4)
    have he : (top (U : Set P)) ⁻¹' S.exhaustion 4 = univ :=
      eq_univ_of_forall hall
    rwa [he] at h
  have htail : top (U : Set P) u ∈ (stage0 S).tail 1 := by
    change top (U : Set P) u ∈ originalTail S 4
    rw [S.exhaustion_eq] at hu
    change ¬ S.function (top (U : Set P) u) ≤ S.inputs.level 4 at hu
    exact (lt_of_not_ge hu).le
  have hside : top (U : Set P) u ∈ sideSet U (minusSide 1) := by
    change top (U : Set P) u ∈ range (top (U : Set P))
    exact mem_range_self u
  obtain ⟨x,hx⟩ := H1F.anchoredOriginalRealization_stagesMeetFrontier R (stage0 S)
    1 (by norm_num) _ ⟨htail,hside⟩
  exact ⟨x,hx.2⟩

/-- The actual anchored frontier provides positive generator count, the
normal-generation premise, and all contractions in one actual open band. -/
theorem anchored_i5_collar_actual_input (R : OriginalRealization U) :
    let S := H1F.anchoredOriginalRealization R
    let X := originalTail S 4
    ∃ b : ℕ, 4 ≤ b ∧ IsClosed X ∧ IsOpen (band S 0 b) ∧
      ∃ G : LoopFamily (frontier X), 0 < G.count ∧
        I5C.GeneratesPi1Normal G.base G.loop ∧
        ∀ i, ∃ F : (G.ambient i).Homotopy (Path.refl (G.base i).val),
          ∀ z, F z ∈ band S 0 b := by
  let S := H1F.anchoredOriginalRealization R
  let X := originalTail S 4
  let N := originalNeat S 4
  have hX : IsClosed X := isClosed_le continuous_const S.data.smooth.continuous
  have hK : IsCompact (frontier X) := H1I2.frontier_compact_of_upper_tail S 4 Subset.rfl
  have hdeep : X ⊆ {w | S.inputs.level (0 + 1) < S.function w} :=
    fun w hw => (level_strictMono S (by norm_num : 0 + 1 < 4)).trans_le hw
  obtain ⟨a,ha⟩ := anchored_initial_positive_frontier R
  obtain ⟨G,_⟩ := interiorLoopFamilyTarget_holds X N hK (compactFrontierFGTarget_holds X N hK)
  let G' := G.addConstant ⟨a,ha⟩
  obtain ⟨b,hb,F,hF⟩ := ambientContractionsTarget_holds S 0 4 X hX hdeep G'
  exact ⟨b,hb,hX,isOpen_band S 0 b,G',Nat.succ_pos _,G'.collar_generates,fun i => ⟨F i,hF i⟩⟩

end Poincare4D.H1.Handle.I5X
