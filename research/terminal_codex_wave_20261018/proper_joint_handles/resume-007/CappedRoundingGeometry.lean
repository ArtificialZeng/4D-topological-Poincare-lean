import NativeComparisonFamily

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeCriticalAttachment
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- The whole original ends and all existing closed end boxes are protected. -/
def protectedEnds {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    {a b : ℝ} {N : Set (CappedCylinder (U:Set P))} (F : JointFamily U g f₀ f₁ a b N) :
    Set (CappedCylinder (U:Set P)) :=
  (range (bottom (U:Set P)) ∪ range (top (U:Set P))) ∪ endRegion U F.bottom F.top

omit [T2Space P] in
theorem interior_chart_avoids_ends {g : CappedCylinder (U:Set P)→ℝ}
    {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (F : JointFamily U g f₀ f₁ a b N)
    (p : {x | g x∈Icc a b ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x}) :
    Disjoint (F.interior.D p).χ.target (protectedEnds U F) := by
  apply disjoint_left.mpr
  intro x hx hs
  rcases hs with hs | hs
  · have hb : ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsBoundaryPoint x := by
      change x∈((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (CappedCylinder (U:Set P))
      rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
      exact hs
    exact (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).isBoundaryPoint_iff_not_isInteriorPoint x).mp hb
      (F.interior.interior p x hx)
  · exact Set.disjoint_left.mp (F.interior.avoids p) hx hs

variable {k : ℕ} {hk : k≤5} {c a : ℝ} {g : CappedCylinder (U:Set P)→ℝ}
  (D : MorseChart 5 k hk c fiveModel g) (q : RoundingData D a)

/-- A genuine open W-neighborhood of both ends, obtained as the complement
of the actual compact chart modification. No end germ agreement is assumed. -/
theorem exists_rounding_complement (S : Set (CappedCylinder (U:Set P)))
    (hS : Disjoint D.χ.target S) :
    ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧ S⊆O ∧
      EqOn (roundedFunction D q) (fun x=>g x+q.ε) O ∧
      (∀ s, EqOn (comparisonFamily D q s) (fun x=>g x-c+q.ε*(1-2*s)) O) := by
  refine ⟨(roundingRegion D q)ᶜ,(isCompact_roundingRegion D q).isClosed.isOpen_compl,?_,?_,?_⟩
  · intro x hx hK
    exact Set.disjoint_left.mp hS (roundingRegion_subset_target D q hK) hx
  · intro x hx
    exact roundedFunction_outside D q hx
  · intro s x hx
    exact comparisonFamily_outside D q hx s

theorem contMDiff_rounded_native
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ (roundedFunction D q) := by
  apply (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (I:=(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) fiveCoordinates).mp
  exact contMDiff_roundedFunction D q
    ((ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) fiveCoordinates).mpr hg)

theorem isCompact_rounding_perturbation :
    IsCompact (tsupport (fun x=>roundedFunction D q x-(g x+q.ε))) := by
  apply (isCompact_roundingRegion D q).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isCompact_roundingRegion D q).isClosed
  intro x hx
  by_contra hn
  exact hx (sub_eq_zero.mpr (roundedFunction_outside D q hn))

theorem isCompact_rounded_sublevel
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ t : ℝ, IsCompact {x | g x≤t}) (t : ℝ) :
    IsCompact {x | roundedFunction D q x≤t} := by
  apply ((isCompact_roundingRegion D q).union (hsub (t-q.ε))).of_isClosed_subset
    (isClosed_le (contMDiff_rounded_native U D q hg).continuous continuous_const)
  intro x hx
  by_cases hK : x∈roundingRegion D q
  · exact Or.inl hK
  · right
    have hv := roundedFunction_outside D q hK
    change g x ≤ t-q.ε
    change roundedFunction D q x ≤ t at hx
    linarith

/-- Joint smoothness in the ORIGINAL native J, not a boundaryless model. -/
theorem contMDiff_comparison_native
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun z : CappedCylinder (U:Set P)×ℝ => comparisonFamily D q z.2 z.1) := by
  have hr := (contMDiff_rounded_native U D q hg).comp
    (contMDiff_fst (N:=ℝ) (I:=(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (J:=𝓘(ℝ,ℝ)))
  have hg' := hg.comp (contMDiff_fst (N:=ℝ) (I:=(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (J:=𝓘(ℝ,ℝ)))
  have hs := contMDiff_snd (M:=CappedCylinder (U:Set P)) (N:=ℝ)
    (I:=(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (J:=𝓘(ℝ,ℝ)) (n:=∞)
  exact ((contMDiff_const.sub hs).mul (hr.sub contMDiff_const)).add
    (hs.mul ((hg'.sub contMDiff_const).sub contMDiff_const))

/-- Scalar-critical regularity of the actual comparison is proved from the
original isolated critical band, not assumed for the comparison itself. -/
theorem comparison_native_no_critical
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hu : ∀ x, g x∈Icc (c-a) (c+a) → x=D.p ∨
      ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x)
    (s : ℝ) (hs : s∈Icc 0 1) (x : CappedCylinder (U:Set P))
    (hx : |comparisonFamily D q s x|≤2*q.τ) :
    ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (comparisonFamily D q s) x := by
  rw [←isCriticalPointAt_transContinuousLinearEquiv_iff
    ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) fiveCoordinates]
  apply comparisonFamily_no_critical D q
    ((ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) fiveCoordinates).mpr hg) _ s hs x hx
  intro y hy
  rcases hu y hy with he | hn
  · exact Or.inl he
  · exact Or.inr (fun h => hn ((isCriticalPointAt_transContinuousLinearEquiv_iff
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) fiveCoordinates g y).mp h))

end Poincare4D.NativeCriticalAttachment
