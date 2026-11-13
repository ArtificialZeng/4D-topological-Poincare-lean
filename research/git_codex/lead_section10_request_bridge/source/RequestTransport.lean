import RequestBridge

/-! Elementary reindexing and compact restriction. Original theorem INCOMPLETE.
All geometric objects in the conclusions are restrictions of supplied objects. -/
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10RequestBridge
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N}

/-- Bijection of labels, keeping all tower maps. -/
def reindexTowerFamily {S : Set (W U)} (F : TowerFamily S) (e : Fin F.count ≃ Fin F.count) :
    TowerFamily S where
  count := F.count
  tree := fun j => F.tree (e j)
  tower := fun j => F.tower (e j)
  disjoint := by
    intro i j hij
    apply F.disjoint
    intro h
    exact hij (e.injective h)

/-- Coverage and the N-dependent attachment proofs travel with the same labels. -/
def PostPassTowers.reindex (X : PostPassTowers N C)
    (e : ∀ i, Fin (X.XT i).count ≃ Fin (X.XT i).count) : PostPassTowers N C where
  XT := fun i => reindexTowerFamily (X.XT i) (e i)
  pair := fun i j => X.pair i (e i j)
  coverage := fun i => (Equiv.prodCongr (e i) (Equiv.refl Bool)).trans (X.coverage i)
  coverage_eq := fun i j b => X.coverage_eq i (e i j) b
  sourceFrame := fun i j => X.sourceFrame i (e i j)
  targetFrame := fun i j => X.targetFrame i (e i j)
  source_tower := fun i j => X.source_tower i (e i j)
  target_tower := fun i j => X.target_tower i (e i j)
  attachment := fun i j => X.attachment i (e i j)

def RequestFamily.reindex {X : PostPassTowers N C} (J : RequestFamily N C X)
    (e : ∀ i, Fin (X.XT i).count ≃ Fin (X.XT i).count) : RequestFamily N C (X.reindex e) where
  BsourceFrame := J.BsourceFrame
  BtargetFrame := J.BtargetFrame
  Bsource := J.Bsource
  Btarget := J.Btarget
  Bmorse := J.Bmorse
  Xmorse := fun i j => J.Xmorse i (e i j)

theorem reindex_pair (X : PostPassTowers N C)
    (e : ∀ i, Fin (X.XT i).count ≃ Fin (X.XT i).count) (i : ℕ) (j : Fin (X.XT i).count) :
    (X.reindex e).pair i j = X.pair i (e i j) := rfl

theorem reindex_coverage (X : PostPassTowers N C)
    (e : ∀ i, Fin (X.XT i).count ≃ Fin (X.XT i).count) (i : ℕ)
    (j : Fin (X.XT i).count) (b : Bool) :
    (X.reindex e).coverage i (j,b) = X.coverage i (e i j,b) := rfl

theorem reindex_Xrequest {X : PostPassTowers N C} (J : RequestFamily N C X)
    (e : ∀ i, Fin (X.XT i).count ≃ Fin (X.XT i).count) (i : ℕ) (j : Fin (X.XT i).count) :
    (J.reindex e).Xrequest i j = J.Xrequest i (e i j) := rfl

theorem reindex_Brequest {X : PostPassTowers N C} (J : RequestFamily N C X)
    (e : ∀ i, Fin (X.XT i).count ≃ Fin (X.XT i).count) (i : ℕ) (j : Fin (T.Bconstructed i).count) :
    (J.reindex e).Brequest i j = J.Brequest i j := rfl

section CompactRestriction
variable {L : Type} [TopologicalSpace L] [T2Space L] {Q : LevelTree}

/-- Normal-radius inclusion keeps both actual complex coordinates. -/
def compactRadiusInclusion (ρ' ρ : ℝ) (h : ρ' ≤ ρ) :
    C(ThreadingContract.CompactHandle Q ρ', ThreadingContract.CompactHandle Q ρ) :=
  ⟨fun z => (z.1, ⟨z.2.val, mem_closedBall_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp z.2.property).trans h)⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩

theorem compactRadiusInclusion_injective (ρ' ρ : ℝ) (h : ρ' ≤ ρ) :
    Injective (compactRadiusInclusion (Q := Q) ρ' ρ h) := by
  intro x y hxy
  apply Prod.ext
  · exact congrArg (fun z : ThreadingContract.CompactHandle Q ρ => z.1) hxy
  · apply Subtype.ext
    exact congrArg (fun z : ThreadingContract.CompactHandle Q ρ => z.2.val) hxy

theorem compactInOpen_radius (ρ' ρ : ℝ) (h : ρ' ≤ ρ)
    (hρ : ρ < GlobalSelfPlumbing.normalRadius) (z : ThreadingContract.CompactHandle Q ρ') :
    ThreadingContract.compactInOpen Q ρ hρ (compactRadiusInclusion ρ' ρ h z) =
      ThreadingContract.compactInOpen Q ρ' (h.trans_lt hρ) z := rfl

/-- Restrict a supplied chosen chart and retain its full open extension/collar. -/
def restrictChosenHandle {F : ThreadingContract.FramedTower L Q}
    {ρ : ℝ} {hρ : 0 < ρ ∧ ρ < GlobalSelfPlumbing.normalRadius}
    (D : ThreadingContract.ChosenHandle F ρ hρ) (ρ' : ℝ)
    (hρ' : 0 < ρ' ∧ ρ' < GlobalSelfPlumbing.normalRadius) (h : ρ' ≤ ρ) :
    ThreadingContract.ChosenHandle F ρ' hρ' where
  openChart := D.openChart
  open_embedding := D.open_embedding
  in_tower := D.in_tower
  exact_frame := D.exact_frame
  compactChart := D.compactChart.comp (compactRadiusInclusion ρ' ρ h)
  compact_embedding := (D.compactChart.comp (compactRadiusInclusion ρ' ρ h)).continuous.isClosedEmbedding
    (D.compact_embedding.injective.comp (compactRadiusInclusion_injective ρ' ρ h))
  restrict_eq := by
    intro z
    exact D.restrict_eq (compactRadiusInclusion ρ' ρ h z)

theorem restricted_compact_chart {F : ThreadingContract.FramedTower L Q}
    {ρ : ℝ} {hρ : 0 < ρ ∧ ρ < GlobalSelfPlumbing.normalRadius}
    (D : ThreadingContract.ChosenHandle F ρ hρ) (ρ' : ℝ)
    (hρ' : 0 < ρ' ∧ ρ' < GlobalSelfPlumbing.normalRadius) (h : ρ' ≤ ρ)
    (z : ThreadingContract.CompactHandle Q ρ') :
    (restrictChosenHandle D ρ' hρ' h).compactChart z =
      D.compactChart (compactRadiusInclusion ρ' ρ h z) := rfl
end CompactRestriction

/-- Compact restriction of a supplied return uses the same tube and flow.
Its chart is the literal restriction of the selected returned chart. -/
def restrictReturnedHandle {Q : LevelTree} {Φ : ThreadingContract.LocalMorseFlow R}
    {S₀ S₁ : Set (W U)} {F₀ : ThreadingContract.ActualFramedTower R S₀ Q}
    {F₁ : ThreadingContract.ActualFramedTower R S₁ Q}
    {ρ : ℝ} {hρ : 0 < ρ ∧ ρ < GlobalSelfPlumbing.normalRadius}
    {D : ThreadingContract.ChosenHandle F₀.framed ρ hρ} {protectedSet : Set (W U)}
    {tube : ThreadingContract.SameTrackTube R Φ S₀ S₁ protectedSet}
    (H : ThreadingContract.ReturnedHandle F₀ F₁ D tube) (ρ' : ℝ)
    (hρ' : 0 < ρ' ∧ ρ' < GlobalSelfPlumbing.normalRadius) (h : ρ' ≤ ρ) :
    ThreadingContract.ReturnedHandle F₀ F₁ (restrictChosenHandle D ρ' hρ' h) tube where
  contained := by
    rintro _ ⟨z,rfl⟩
    exact H.contained ⟨compactRadiusInclusion ρ' ρ h z,rfl⟩
  chart := H.chart.comp (compactRadiusInclusion ρ' ρ h)
  embedding := (H.chart.comp (compactRadiusInclusion ρ' ρ h)).continuous.isClosedEmbedding
    (H.embedding.injective.comp (compactRadiusInclusion_injective ρ' ρ h))
  transport_eq := fun z => H.transport_eq (compactRadiusInclusion ρ' ρ h z)
  in_original_tower := by
    rintro _ ⟨z,rfl⟩
    exact H.in_original_tower ⟨compactRadiusInclusion ρ' ρ h z,rfl⟩
  exact_return_frame := fun z hz => H.exact_return_frame (compactRadiusInclusion ρ' ρ h z) hz

end Poincare4D.Section10RequestBridge
