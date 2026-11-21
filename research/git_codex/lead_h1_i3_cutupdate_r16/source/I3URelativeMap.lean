import I3CStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def SameSideSlices (A T : Set (W U)) : Prop :=
  ∀ s, A ∩ sideSet U s = T ∩ sideSet U s

def sideBack {A T : Set (W U)} (hS : SameSideSlices A T) (s : Side) :
    C(SidePart s T, SidePart s A) :=
  inc _ _ (hS s).ge

def mapMark {A T : Set (W U)} (h : A ⊆ T) (M : MarkedPath A) : MarkedPath T where
  side := M.side
  left := intoSide M.side h M.left
  right := intoSide M.side h M.right
  path := M.path.map (inc A T h).continuous

theorem relative_word_maps {A T : Set (W U)} (h : A ⊆ T) {j : ℕ} {M : Fin j → MarkedPath A}
    {s : Side} {p q : SidePart s A} {γ : Path (intoTail s A p) (intoTail s A q)}
    (hγ : RelativeWord M s γ) :
    RelativeWord (fun i => mapMark h (M i)) s (p := intoSide s h p) (q := intoSide s h q)
      (γ.map (inc A T h).continuous) := by
  let e := inc A T h
  induction hγ with
  | ofSide δ =>
    have he := Path.ext (γ₁ := ((δ.map (intoTail _ A).continuous).map e.continuous))
      (γ₂ := (δ.map (intoSide _ h).continuous).map (intoTail _ T).continuous) rfl
    rw [he]
    exact .ofSide _
  | ofMark i => exact .ofMark i
  | hom _ hh ih =>
    obtain ⟨H⟩ := hh
    exact .hom ih ⟨H.map e⟩
  | reverse _ ih =>
    rw [← Path.map_symm]
    exact .reverse ih
  | concat _ _ ih₁ ih₂ =>
    rw [Path.map_trans]
    exact .concat ih₁ ih₂

theorem relative_word_lifts {A T : Set (W U)} (h : A ⊆ T) (hS : SameSideSlices A T)
    {j : ℕ} {M : Fin j → MarkedPath A} {s : Side} {p q : SidePart s T}
    {γ : Path (intoTail s T p) (intoTail s T q)}
    (hγ : RelativeWord (fun i => mapMark h (M i)) s γ) :
    ∃ δ : Path (intoTail s A (sideBack hS s p)) (intoTail s A (sideBack hS s q)),
      RelativeWord M s δ ∧ (δ.map (inc A T h).continuous).Homotopic γ := by
  let e := inc A T h
  induction hγ with
  | ofSide δ =>
    refine ⟨(δ.map (sideBack hS _).continuous).map (intoTail _ A).continuous,.ofSide _,?_⟩
    rw [Path.ext (γ₁ := (((δ.map (sideBack hS _).continuous).map (intoTail _ A).continuous).map e.continuous))
      (γ₂ := δ.map (intoTail _ T).continuous) rfl]
    exact Path.Homotopic.refl _
  | ofMark i => exact ⟨(M i).path,.ofMark i,Path.Homotopic.refl _⟩
  | hom _ hh ih =>
    obtain ⟨δ,hδ,hHom⟩ := ih
    exact ⟨δ,hδ,hHom.trans hh⟩
  | reverse _ ih =>
    obtain ⟨δ,hδ,hh⟩ := ih
    refine ⟨δ.symm,.reverse hδ,?_⟩
    rw [← Path.map_symm]
    exact hh.symm₂
  | concat _ _ ih₁ ih₂ =>
    obtain ⟨δ,hδ,hh⟩ := ih₁
    obtain ⟨η,hη,hg⟩ := ih₂
    refine ⟨δ.trans η,.concat hδ hη,?_⟩
    rw [Path.map_trans]
    exact hh.hcomp hg

end Poincare4D.H1.Handle.I3U
