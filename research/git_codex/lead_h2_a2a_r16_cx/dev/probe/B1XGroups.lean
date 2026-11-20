import B1XMarks
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff ContinuousMap FundamentalGroupoid

namespace Poincare4D.B1X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open DifferentialGeometry.Topology A2X B2S

section Homotopy

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem pi1_map_comp_apply (f : C(X,Y)) (g : C(Y,Z)) (x : X)
    (a : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x a =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) := by
  apply End.homEquiv.injective
  change ((FundamentalGroupoid.map (g.comp f)).map a.toArrow) =
    (FundamentalGroupoid.map g).map ((FundamentalGroupoid.map f).map a.toArrow)
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toArrow
  rw [← hp]
  rfl

/-- A homotopy transports the zero map by basepoint conjugation. -/
theorem pi1_zero_of_homotopy {f g : C(X,Y)} (H : f.Homotopy g) (hg : Pi1ZeroMapR2 g) :
    Pi1ZeroMapR2 f := by
  intro x a
  let N := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  have eq := N.naturality a.toArrow
  have hg' : (FundamentalGroupoid.map g).map a.toArrow = 𝟙 _ :=
    congrArg (fun b : FundamentalGroup Y (g x) => b.toArrow) (hg x a)
  rw [hg', Category.comp_id] at eq
  apply End.homEquiv.injective
  change (FundamentalGroupoid.map f).map a.toArrow = 𝟙 _
  let α := N.app (FundamentalGroupoid.mk x)
  have cmp : (FundamentalGroupoid.map f).map a.toArrow ≫ α = 𝟙 _ ≫ α := by
    rw [Category.id_comp]
    exact eq
  exact (cancel_mono α).mp cmp

/-- An injective marked target inclusion reflects the zero assertion. -/
theorem pi1_zero_of_injective_target {f : C(X,Y)} (j : C(Y,Z))
    (hj : ∀ y, Injective (FundamentalGroup.map j y)) (h : Pi1ZeroMapR2 (j.comp f)) :
    Pi1ZeroMapR2 f := by
  intro x a
  apply hj (f x)
  simpa only [pi1_map_comp_apply, map_one] using h x a

end Homotopy

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {L : Layout w} {S : SlabLayout L} {i : ℕ}
  {E : SlabPushR2 S i}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem rawLower_subset_Y (hfm : w.first i < w.middle i) : w.Ylower i ⊆ w.Y i := by
  intro x hx
  rcases hx with ⟨hy,_⟩ | hx
  · exact hy
  · have hsub : tail w (w.middle i) ⊆ interior (tail w (w.first i)) :=
      (tail_antitone (O := O) hfm).trans (O.ends.raw.nested _)
    exact ⟨(O.ends.raw.closed _).frontier_subset hx, fun hy => hx.2 (hsub (interior_subset hy))⟩

theorem rawUpper_subset_Y (hfm : w.first i < w.middle i) : w.Yupper i ⊆ w.Y i := by
  intro x hx
  rcases hx with ⟨hy,_⟩ | hx
  · exact hy
  · have hsub : tail w (w.middle i) ⊆ interior (tail w (w.first i)) :=
      (tail_antitone (O := O) hfm).trans (O.ends.raw.nested _)
    exact ⟨interior_subset (hsub ((O.ends.raw.closed _).frontier_subset hx)), hx.2⟩

/-- The carrier clause of SlabFaceMapsR2 already follows from actual A2. -/
theorem actual_Ymap_in_carrier (h : E1SelectionR2 w) (i : ℕ) (x : w.Y i) :
    (actualSlabPush h (a2Layout h) i).Ymap x ∈ ((a2Layout h).Yplus i).carrier := by
  rw [((actualA2_holds h).2 i).1]
  exact Or.inl (mem_range_self x)

theorem pi1Data_of_face_isos {Z : RelTriad U}
    (hl : Pi1Iso Z.lower Z.carrier Z.lower_in) (hu : Pi1Iso Z.upper Z.carrier Z.upper_in) :
    Pi1Data Z where
  lower := hl
  upper := hu
  lower_meets y := let ⟨a,ha⟩ := hl.1 y; ⟨a,ha.symm⟩
  upper_meets y := let ⟨a,ha⟩ := hu.1 y; ⟨a,ha.symm⟩

variable (I : SlabFaceMapsR2 E)

/-- Restrict the specified lower deformation to the actual pushed raw lower face. -/
def lower_comparison_homotopy :
    ((inc (L.Yplus i).lower (L.Yplus i).carrier (L.Yplus i).lower_in).comp I.lower).Homotopy
      (I.carrier.comp (inc (w.Ylower i) (w.Y i) I.lower_in)) :=
  I.lowerRet.deform.compContinuousMap
    ⟨fun x => ⟨I.carrier (inc _ _ I.lower_in x),I.lower_range x⟩,
      (I.carrier.continuous.comp (inc _ _ I.lower_in).continuous).subtype_mk _⟩

/-- Restrict the specified upper deformation to the actual pushed raw upper face. -/
def upper_comparison_homotopy :
    ((inc (L.Yplus i).upper (L.Yplus i).carrier (L.Yplus i).upper_in).comp I.upper).Homotopy
      (I.carrier.comp (inc (w.Yupper i) (w.Y i) I.upper_in)) :=
  I.upperRet.deform.compContinuousMap
    ⟨fun x => ⟨I.carrier (inc _ _ I.upper_in x),I.upper_range x⟩,
      (I.carrier.continuous.comp (inc _ _ I.upper_in).continuous).subtype_mk _⟩

/-- The three frozen zero-map clauses follow from raw Y and injectivity
of the two actual marked inclusions. The homotopies may move basepoints. -/
theorem three_zero_maps
    (hY : ∀ y : w.Y i, Subsingleton (FundamentalGroup (w.Y i) y))
    (hmark : Pi1Data (L.Yplus i)) :
    Pi1ZeroMapR2 I.carrier ∧ Pi1ZeroMapR2 I.lower ∧ Pi1ZeroMapR2 I.upper := by
  have hC : Pi1ZeroMapR2 I.carrier := fun y a => by rw [(hY y).elim a 1, map_one]
  refine ⟨hC,?_,?_⟩
  · apply pi1_zero_of_injective_target _ (fun y => (hmark.lower.2.2 y).1)
    apply pi1_zero_of_homotopy (lower_comparison_homotopy I)
    intro x a
    rw [pi1_map_comp_apply]
    exact hC _ _
  · apply pi1_zero_of_injective_target _ (fun y => (hmark.upper.2.2 y).1)
    apply pi1_zero_of_homotopy (upper_comparison_homotopy I)
    intro x a
    rw [pi1_map_comp_apply]
    exact hC _ _

/-- Compiled equivalence isolating the group-theoretic residue. Non-vacuity
of the actual full face maps is a separate geometric obligation. -/
theorem b1_iff_marked_groups {Es : ∀ i, SlabPushR2 S i} (Is : ∀ i, SlabFaceMapsR2 (Es i)) :
    B1TargetR2 L Is ↔ ∀ i, (∀ y : w.Y i, Subsingleton (FundamentalGroup (w.Y i) y)) ∧
      Pi1Data (L.Yplus i) ∧ Pi1Data (L.Qplus i) := by
  constructor
  · intro h i
    obtain ⟨hy,_,_,_,hyplus,hqplus⟩ := h i
    exact ⟨hy,hyplus,hqplus⟩
  · intro h i
    obtain ⟨hy,hyplus,hqplus⟩ := h i
    obtain ⟨zC,zL,zU⟩ := three_zero_maps (Is i) hy hyplus
    exact ⟨hy,zC,zL,zU,hyplus,hqplus⟩

end Poincare4D.B1X
