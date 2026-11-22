import B2COrderedCancellationR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z}

/-- The remaining geometric producer selects an actual first 0/1 crossing
in the working band of an ordered state containing a minimum. -/
def B2CZeroOneCrossingSupplyR3b (A : AdmissibleInputR3 D) : Prop :=
  Pi1Data Z → ∀ S : AdmissibleState A, Ordered S.val → 0 < countIndex S.val 0 →
  ∃ C : NativePair S.val, Index S.val C.p = 0 ∧
    B2CActiveStripBand A S.val C.strip ∧ Nonempty (OneCrossing C)

private theorem indexSet_after_pair {S T : MorseState D} {p q : W U}
    (hc : Crit T = Crit S \ {p,q}) (hi : ∀ x ∈ Crit T, Index T x = Index S x) (k : ℕ) :
    Crit T ∩ {x | Index T x = k} = (Crit S ∩ {x | Index S x = k}) \ {p,q} := by
  ext x
  constructor
  · intro hx
    have hS := hc ▸ hx.1
    exact ⟨⟨hS.1,(hi x hx.1).symm.trans hx.2⟩,hS.2⟩
  · intro hx
    have hT : x ∈ Crit T := hc.symm ▸ (show x ∈ Crit S \ {p,q} from ⟨hx.1.1,hx.2⟩)
    exact ⟨hT,(hi x hT).trans hx.1.2⟩

theorem counts_after_zero_oneR3b {S T : MorseState D} (C : NativePair S)
    (hp : Index S C.p = 0)
    (hc : Crit T = Crit S \ {C.p,C.q}) (hi : ∀ x ∈ Crit T, Index T x = Index S x) :
    countIndex T 0 + 1 = countIndex S 0 ∧
      ∀ k, 2 ≤ k → countIndex T k = countIndex S k := by
  have hq : Index S C.q = 1 := by rw [C.adjacent,hp]
  constructor
  · unfold countIndex
    rw [indexSet_after_pair hc hi]
    have hset : (Crit S ∩ {x | Index S x = 0}) \ {C.p,C.q} =
        (Crit S ∩ {x | Index S x = 0}) \ {C.p} := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.1,fun h => hx.2 (Or.inl h)⟩
      · rintro ⟨hx,hp'⟩
        refine ⟨hx,?_⟩
        rintro (he | he)
        · exact hp' he
        · have hh : Index S x = 0 := hx.2
          rw [he,hq] at hh
          omega
    rw [hset]
    exact ncard_sdiff_singleton_add_one (show C.p ∈ Crit S ∩ {x | Index S x = 0} from ⟨C.pcrit,hp⟩)
      (S.critical.subset inter_subset_left)
  · intro k hk
    unfold countIndex
    rw [indexSet_after_pair hc hi]
    congr 1
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      refine ⟨hx,?_⟩
      rintro (h | h)
      · have hh : Index S x = k := hx.2
        rw [h,hp] at hh
        omega
      · have hh : Index S x = k := hx.2
        rw [h,hq] at hh
        omega

/-- After the geometric selection, cancellation preserves the band and
the ordering of survivors. Iterate on the exact number of minima. -/
theorem b2s3R3b_of_zero_one_crossings {A : AdmissibleInputR3 D}
    (supplier : B2CZeroOneCrossingSupplyR3b A) : B2S3R3b A := by
  intro _ hπ S hOrder
  generalize hn : countIndex S.val 0 = n
  induction n generalizing S with
  | zero =>
      refine ⟨S,b2c_changes_refl S.val,?_,fun _ _ => rfl⟩
      intro x hx
      have h := (b2c_countIndex_zero_iff S.val 0).mp hn x hx
      change 1 ≤ Index S.val x
      omega
  | succ n ih =>
      obtain ⟨C,hp,hBand,⟨X⟩⟩ := supplier hπ S hOrder (by omega)
      obtain ⟨T,hChange,hC,hIdx,hHeight⟩ :=
        banded_pairRemoval_preserves_heightsR3b A X (clearance_active_bandR3 A X hBand)
      have hOrdT : Ordered T.val := by
        intro p hp' q hq' he
        rw [hHeight p hp',hHeight q hq']
        have hpp : p ∈ Crit S.val := (hC ▸ hp').1
        have hqq : q ∈ Crit S.val := (hC ▸ hq').1
        exact hOrder p hpp q hqq (by simpa [hIdx p hp',hIdx q hq'] using he)
      obtain ⟨hDrop,hCounts⟩ := counts_after_zero_oneR3b C hp hC hIdx
      obtain ⟨R,hR,hAllowed,hKeep⟩ := ih T hOrdT (by omega)
      exact ⟨R,b2c_changes_trans hChange hR,hAllowed,fun k hk => (hKeep k hk).trans (hCounts k hk)⟩

end Poincare4D.B2S
