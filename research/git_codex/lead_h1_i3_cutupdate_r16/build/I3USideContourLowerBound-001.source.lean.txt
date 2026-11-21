import I3UMarkedPresentation
import I3UInteriorCount

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3DiskSource

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def SideHasRepresentatives (Y : Set (W U)) (s : Side) : Prop :=
  ∀ (p q : SidePart s Y) (γ : Path (intoTail s Y p) (intoTail s Y q)),
    ∃ δ : Path p q, γ.Homotopic (δ.map (intoTail s Y).continuous)

private theorem relative_word_one_side {Y : Set (W U)} {k : ℕ}
    {A : Fin k → MarkedPath Y} (s₀ : Side)
    (hA : ∀ i, (A i).side = s₀ → ∃ δ : Path (A i).left (A i).right,
      (A i).path.Homotopic (δ.map (intoTail (A i).side Y).continuous))
    {s : Side} {p q : SidePart s Y} {γ : Path (intoTail s Y p) (intoTail s Y q)}
    (hγ : RelativeWord A s γ) :
    s = s₀ → ∃ δ : Path p q, γ.Homotopic (δ.map (intoTail s Y).continuous) := by
  induction hγ with
  | ofSide δ => exact fun _ => ⟨δ,Path.Homotopic.refl _⟩
  | ofMark i => exact hA i
  | hom _ h ih =>
    intro hs
    obtain ⟨δ,hδ⟩ := ih hs
    exact ⟨δ,h.symm.trans hδ⟩
  | reverse _ ih =>
    intro hs
    obtain ⟨δ,hδ⟩ := ih hs
    refine ⟨δ.symm,?_⟩
    rw [← Path.map_symm]
    exact hδ.symm₂
  | concat _ _ ih₁ ih₂ =>
    intro hs
    obtain ⟨δ,hδ⟩ := ih₁ hs
    obtain ⟨η,hη⟩ := ih₂ hs
    refine ⟨δ.trans η,?_⟩
    rw [Path.map_trans]
    exact hδ.hcomp hη

theorem disk_retained_of_empty_level {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (i : Fin E.presentation.count)
    (hNo : ¬ (diskFrontierPreimage N (E.disk i).read).Nonempty) :
    MapsTo (E.disk i).read cutDisk X := by
  let f := (E.disk i).read
  let g := N.ρ ∘ f
  have hc : ContinuousOn g cutDisk := N.smooth.continuous.comp_continuousOn (E.disk i).smooth.continuousOn
  have hConn : IsPreconnected (g '' cutDisk) := (convex_closedBall (0 : Disk 2) 1).isPreconnected.image _ hc
  have hSign : g '' cutDisk ⊆ Iio N.c ∨ g '' cutDisk ⊆ Ioi N.c :=
    hConn.subset_or_subset isOpen_Iio isOpen_Ioi
      (disjoint_left.mpr (fun a ha hb => lt_asymm (show a < N.c from ha) (show N.c < a from hb))) (by
        rintro _ ⟨z,hz,rfl⟩
        exact (lt_or_gt_of_ne fun h => hNo ⟨z,hz,h⟩).elim Or.inl Or.inr)
  let z := Complex.orthonormalBasisOneI.repr (lowerSemicircle 0).val
  have hz : z ∈ cutDisk := DGP.diskMap Complex.orthonormalBasisOneI.repr (lowerSemicircle 0).property
  have hp := hSign.resolve_left (fun h =>
    lt_asymm (h (mem_image_of_mem g hz)) ((E.boundary i).lower_strict 0))
  intro v hv
  exact Eq.mpr (congrArg (fun Y : Set (W U) => f v ∈ Y) N.eq)
    (show N.c ≤ g v from (hp (mem_image_of_mem g hv)).le)

theorem side_representatives_if_no_side_contours {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (hLink : ExchangeGeometry.MarkedReads E) (s : Side)
    (h : ∀ i, (E.presentation.mark i).side = s →
      ¬ (diskFrontierPreimage N (E.disk i).read).Nonempty) :
    SideHasRepresentatives X s := by
  have hA (i : Fin E.presentation.count) (hi : (E.presentation.mark i).side = s) :
      ∃ δ : Path (E.presentation.mark i).left (E.presentation.mark i).right,
        (E.presentation.mark i).path.Homotopic
          (δ.map (intoTail (E.presentation.mark i).side X).continuous) := by
    obtain ⟨C⟩ := hLink i
    exact retained_marked_read_relation C (E.boundary i) (E.disk i).smooth.continuousOn
      (disk_retained_of_empty_level E i (h i hi))
  intro p q γ
  exact relative_word_one_side s hA (E.presentation.spans s p q γ) rfl

theorem two_side_obstructions_require_two_contours {B X : Set (W U)} {N : NeatFrontier U X}
    {n : ℕ} (S : ExchangeState B n N) (hLink : ExchangeGeometry.MarkedReads S.geometry)
    (hb : ¬ SideHasRepresentatives X .bottom) (ht : ¬ SideHasRepresentatives X .top) :
    2 ≤ S.complexity := by
  classical
  let E := S.geometry
  have h (s : Side) (hNot : ¬ SideHasRepresentatives X s) :
      ∃ i, (E.presentation.mark i).side = s ∧
        (diskFrontierPreimage N (E.disk i).read).Nonempty := by
    by_contra! hNone
    exact hNot (side_representatives_if_no_side_contours E hLink s (fun i hi => by rw [hNone i hi]; simp))
  obtain ⟨i,hi,p,hp⟩ := h .bottom hb
  obtain ⟨j,hj,q,hq⟩ := h .top ht
  let a : E.Components := ⟨i,⟨_,p,hp,rfl⟩⟩
  let b : E.Components := ⟨j,⟨_,q,hq,rfl⟩⟩
  have hab : a ≠ b := by
    intro he
    have h₁ : i = j := congrArg Sigma.fst he
    exact Side.noConfusion (hi.symm.trans (h₁ ▸ hj))
  let f : Fin 2 → E.Components := fun k => if k = 0 then a else b
  have hf : Injective f := by
    intro k l he
    fin_cases k <;> fin_cases l <;> simp_all [f,Ne.symm hab]
  let _ : Finite E.Components := S.finite_contours
  let _ : Fintype E.Components := Fintype.ofFinite _
  simpa only [ExchangeState.complexity,Nat.card_eq_fintype_card,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

end Poincare4D.H1.Handle.I3U
