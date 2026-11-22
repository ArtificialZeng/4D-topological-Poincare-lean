import H345MasterR4

/-! Row 6 (Original disks, caps, finite general position):
compiled T3 connection composition and exact T3 gap propositions. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.RAU

open OriginalCountableMorseDecomposition Section10Skeleton
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualFiniteSelfTransversality ActualFiniteTripleExclusion

/-! ## T3 CONNECTED internal composition (Row 6 self-transversality + triple exclusion) -/

/-- Row 6's two accepted 4-manifold general-position theorems (`finiteSelfTransversalityTarget_holds`
and `finiteTripleExclusionTarget_holds`) compose cleanly on any smooth 4-manifold with boundary `X`
(e.g. a smooth level `FullLevel` or `SmoothFourPiece`), producing a self-transverse, triple-free
relative perturbation fixing outside `U`. -/
theorem r6_generic_immersion_of_selfTransverse_and_tripleExclusion
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z))
    (hprot : InjOn d (S \ U)) :
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z ∈ S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z ∈ S, JFour.IsInteriorPoint (β z)) ∧
      RelativeReplacement d β U ∧
      NativeSelfTransverse β S ∧
      selfTriples β S = ∅ ∧
      (selfPairs β S).Finite ∧
      ActualPairInvolution β S ∧
      (doublePointImages β S).Finite := by
  obtain ⟨β₁, hβ₁, himm₁, hint₁, hrel₁, htrans₁, _, _, _⟩ :=
    finiteSelfTransversalityTarget_holds X d hd S U hS hU himm hint hprot
  rcases hrel₁ with ⟨_, C₁, hC₁c, hC₁sub, hC₁eq, H₁, hH₁end, hH₁out⟩
  have hprot₁ : InjOn β₁ (S \ U) := by
    intro x hx y hy hxy
    have hx' : β₁ x = d x := (hC₁eq x fun hc => hx.2 (hC₁sub hc)).self_of_nhds
    have hy' : β₁ y = d y := (hC₁eq y fun hc => hy.2 (hC₁sub hc)).self_of_nhds
    exact hprot hx hy (hx'.symm.trans (hxy.trans hy'))
  obtain ⟨β, hβ, himm₂, hint₂, htrans₂, hrel₂, htriples, hpairs, hinv, hdbl⟩ :=
    finiteTripleExclusionTarget_holds X β₁ hβ₁ S U hS hU himm₁ hint₁ htrans₁ hprot₁
  rcases hrel₂ with ⟨hβcont, C₂, hC₂c, hC₂sub, hC₂eq, H₂, hH₂end, hH₂out⟩
  refine ⟨β, hβ, himm₂, hint₂, ?_, htrans₂, htriples, hpairs, hinv, hdbl⟩
  refine ⟨hβcont, C₁ ∪ C₂, hC₁c.union hC₂c, union_subset hC₁sub hC₂sub, ?_, ?_⟩
  · intro z hz
    exact (hC₂eq z fun h => hz (Or.inr h)).trans (hC₁eq z fun h => hz (Or.inl h))
  · let t₁ : unitInterval → unitInterval := fun t =>
      ⟨min (2 * t.val) 1, le_min (by linarith [t.property.1]) zero_le_one, min_le_right _ _⟩
    let t₂ : unitInterval → unitInterval := fun t =>
      ⟨max (2 * t.val - 1) 0, le_max_right _ _, max_le (by linarith [t.property.2]) zero_le_one⟩
    have ht₁ : Continuous t₁ :=
      ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _
    have ht₂ : Continuous t₂ :=
      (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
        continuous_const).subtype_mk _
    have hcont : Continuous fun p : unitInterval × ℂ =>
        if p.1.val ≤ (1 / 2 : ℝ) then H₁ (t₁ p.1, p.2) else H₂ (t₂ p.1, p.2) := by
      refine Continuous.if_le (H₁.continuous.comp ((ht₁.comp continuous_fst).prodMk continuous_snd))
        (H₂.continuous.comp ((ht₂.comp continuous_fst).prodMk continuous_snd))
        (continuous_subtype_val.comp continuous_fst) continuous_const ?_
      intro p hp
      have ht1 : t₁ p.1 = 1 := Subtype.ext (by change min (2 * p.1.val) 1 = 1; rw [hp]; norm_num)
      have ht2 : t₂ p.1 = 0 := Subtype.ext (by change max (2 * p.1.val - 1) 0 = 0; rw [hp]; norm_num)
      rw [ht1, ht2, (hH₁end p.2).2, (hH₂end p.2).1]
    refine ⟨⟨_, hcont⟩, ?_, ?_⟩
    · intro z
      constructor
      · change (if (0 : ℝ) ≤ 1 / 2 then _ else _) = d z
        rw [if_pos (by norm_num)]
        have : t₁ 0 = 0 := Subtype.ext (by change min (2 * (0 : ℝ)) 1 = 0; norm_num)
        rw [this, (hH₁end z).1]
      · change (if (1 : ℝ) ≤ 1 / 2 then _ else _) = β z
        rw [if_neg (by norm_num)]
        have : t₂ 1 = 1 := Subtype.ext (by change max (2 * (1 : ℝ) - 1) 0 = 1; norm_num)
        rw [this, (hH₂end z).2]
    · intro t z hz
      change (if t.val ≤ 1 / 2 then _ else _) = d z
      split_ifs
      · exact hH₁out (t₁ t) z hz
      · exact (hH₂out (t₂ t) z hz).trans ((hC₁eq z fun hc => hz (hC₁sub hc)).self_of_nhds)

/-! ## T3 GAP propositions (exact missing statements for Row 6 consumers) -/

/-- GAP R6.1: Producing oriented transverse sheet immersions `H3.OrientedSheets` for a pair of
descending/ascending 2-sphere families in an actual H3 level `T.N i 7` (required by `BSystemR2.sheets`). -/
def R6Gap_H3OrientedSheetsOnBSystem : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : H2R5.BlueprintCore E} (T : H2R5PortBridge.RawMiddle Bc)
    (L : H3.SlabLevelsR2 T) (i : ℕ), Nonempty (H3.BSystemR2 T L i)

/-- GAP R6.2: Producing `H3.AugmentedOrientation` (oriented transverse immersed surfaces in `T.M2 i`)
whose derived intersection signs agree with `T.unverifiedCoefficients i`. -/
def R6Gap_H3AugmentedOrientation : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : H2R5.BlueprintCore E} (T : H2R5PortBridge.RawMiddle Bc) (i : ℕ),
    have hM1M2 : T.M1 i ⊆ T.M2 i := by
      have h := T.remaining_in i
      have h82 : T.M8 i ⊆ T.M2 i := by
        rw [← T.remaining_first i, ← T.remaining_last i]
        exact (h 0).trans ((h 1).trans ((h 2).trans ((h 3).trans ((h 4).trans (h 5)))))
      exact (T.firstIn i).trans h82
    ∃ o : H3.AugmentedOrientation (T.Xsystem i) hM1M2,
      o.Agrees (T.unverifiedCoefficients i)

/-- GAP R6.3: Producing clean embedded Whitney arcs (`WhitneyPair.d_clean`, `a_clean`) and
clean embedded shadow annuli (`H3.CleanAttachment`) on the passed sheets in `T.M2 i`. -/
def R6Gap_H3CleanPostPassAttachments : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : H2R5.BlueprintCore E} (T : H2R5PortBridge.RawMiddle Bc)
    (N : H2R5PortBridge.PassNormalization T) (C : H2R5PortBridge.PostPassConfiguration N),
    ∃ X : H2R5PortBridge.PostPassTowers N C,
      ∀ i j,
        let d := N.descending i
        let a := fun α : H2R5PortBridge.AIndex T i =>
          (⟨fun p => H2R5PortBridge.ascending T i α p, (H2R5PortBridge.ascending T i α).continuous⟩ :
            C((T.Xsystem i).domain α, T.M2 i))
        Set.InjOn (X.attachment i j).shadow {st : unitInterval × unitInterval | st.2.val < 1} ∧
        (∀ s t : unitInterval, s.val < 1 →
          (X.attachment i j).shadow (s, t) ∉
            ({x | (∃ k, x ∈ range (d k)) ∨ ∃ α, x ∈ range (a α)} : Set (T.M2 i))) ∧
        (∀ s t : unitInterval, 0 < s.val → ∀ j',
          (X.attachment i j).shadow (s, t) ∉ range ((X.XT i).tower j').e)

/-- GAP R6.4 (staging gap into master frame): wiring the accepted `H1 I5` closure
(proved using `H1.Handle.DGP.diskGeneralPosition_holds` in `lead_h1_i5_chain_r16_cx/r6`)
into `H345MasterR4`'s `H1LeavesR22.i5` slot. -/
def R6Gap_H1I5MasterWiring : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (seed : OriginalRealization U),
    H1.Handle.i5GeometryW (H1.Handle.H1F.anchoredOriginalRealization seed)

end Poincare4D.RAU
