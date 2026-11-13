import HGResidual

/-! A face-preserving model map preserves both physical boundary strata. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

lemma hg_bottom_top_disjoint : Disjoint (sideSet U .bottom) (sideSet U .top) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx⟩ ⟨u, hu⟩
  have he : (0 : ℝ) = 1 := congrArg (fun z : W U => (z.val.2 : ℝ)) (hx.trans hu.symm)
  norm_num at he

lemma hg_side_unique {y : W U} {s s' : Side} (hs : y ∈ sideSet U s)
    (hs' : y ∈ sideSet U s') : s = s' := by
  cases s <;> cases s'
  · rfl
  · exact False.elim (Set.disjoint_left.mp hg_bottom_top_disjoint hs hs')
  · exact False.elim (Set.disjoint_left.mp hg_bottom_top_disjoint hs' hs)
  · rfl

lemma hg_chart_side_preserved (M : HandleModel X N S O) (i : Fin j)
    {w v : MS (S i).k}
    (hw : w ∈ modelRegion (S i).placement (S i).k)
    (hv : v ∈ modelRegion (S i).placement (S i).k)
    (hface : w ∈ modelFace (S i).placement (S i).k →
      v ∈ modelFace (S i).placement (S i).k)
    {s : Side} (hs : M.chart i w ∈ sideSet U s) : M.chart i v ∈ sideSet U s := by
  have hwf : w ∈ modelFace (S i).placement (S i).k := by
    by_contra hn
    have h := M.off_face i ⟨w, ⟨hw, hn⟩, rfl⟩
    cases s <;> exact h (by first | exact Or.inl hs | exact Or.inr hs)
  have hvf := hface hwf
  cases hp : (S i).placement with
  | interior => simpa [modelFace, hp] using hwf
  | half s' =>
    have hs'w := M.face i s' (Or.inl hp) ⟨w, ⟨hw, hwf⟩, rfl⟩
    have hs'v := M.face i s' (Or.inl hp) ⟨v, ⟨hv, hvf⟩, rfl⟩
    exact hg_side_unique hs hs'w ▸ hs'v
  | mixed s' =>
    have hs'w := M.face i s' (Or.inr hp) ⟨w, ⟨hw, hwf⟩, rfl⟩
    have hs'v := M.face i s' (Or.inr hp) ⟨v, ⟨hv, hvf⟩, rfl⟩
    exact hg_side_unique hs hs'w ▸ hs'v

end Poincare4D.H1.Handle
