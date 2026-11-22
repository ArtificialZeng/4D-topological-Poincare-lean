import I3CPatchWords

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)}
  {B E : Set X} (D : CompactRelativeCover X Eᶜ B E)

def anchorMark {s : Side} {x : X} (a b : SideAnchor s x) : MarkedPath X :=
  ⟨s,a.foot,b.foot,anchoredPath a b (Path.refl x)⟩

theorem relativeWord_of_mark_mem {n : ℕ} {A : Fin n → MarkedPath X}
    (M : MarkedPath X) (h : M ∈ range A) :
    RelativeWord A M.side M.path := by
  obtain ⟨i,rfl⟩ := h
  exact .ofMark i

namespace CompactRelativeCover

variable {s : Side} (H : HighSideMotion s B) (hEB : E ⊆ B) (hInv : Inv2 X)

def pairMark (i j : Fin D.count) : MarkedPath X := by
  classical
  exact if h : (D.patch i ∩ D.patch j).Nonempty then
    anchorMark (D.patchAnchor H hInv i h.choose_spec.1) (D.patchAnchor H hInv j h.choose_spec.2)
    else anchorMark (D.centerAnchor H hInv i) (D.centerAnchor H hInv i)

def baseMark (i : Fin D.count) : MarkedPath X :=
  let p := (D.centerAnchor H hInv i).foot
  anchorMark (SideAnchor.atSide p) (D.chosenAnchor H hEB hInv (intoTail s X p))

variable {n : ℕ} {A : Fin n → MarkedPath X}

theorem pair_word (i j : Fin D.count) {x : X} (hx : x ∈ D.patch i) (hy : x ∈ D.patch j)
    (hm : D.pairMark H hInv i j ∈ range A) :
    RelativeWord A s (anchoredPath (D.patchAnchor H hInv i hx) (D.patchAnchor H hInv j hy)
      (Path.refl x)) := by
  classical
  have ho : (D.patch i ∩ D.patch j).Nonempty := ⟨x,hx,hy⟩
  rw [pairMark,dif_pos ho] at hm
  have hw := relativeWord_of_mark_mem _ hm
  have hMiddle {y : X} (hi : y ∈ D.patch i) (hj : y ∈ D.patch j) :
      range ((D.localRead i hi).trans ((Path.refl y).trans (D.localRead j hj).symm)) ⊆
        D.patch i ∪ D.patch j := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    refine union_subset ((D.localRead_range _ _).trans subset_union_left)
      (union_subset ?_ ((D.localRead_range _ _).trans subset_union_right))
    rintro _ ⟨t,rfl⟩
    exact Or.inl hi
  have h := D.pair_agrees i j ho _ _ (hMiddle ho.choose_spec.1 ho.choose_spec.2) (hMiddle hx hy)
  exact .hom hw ((D.patch_anchoredPath H hInv ho.choose_spec.1 ho.choose_spec.2 _).trans
    ((anchoredPath_hom _ _ h).trans (D.patch_anchoredPath H hInv hx hy _).symm))

theorem state_transition (hm : ∀ i j, D.pairMark H hInv i j ∈ range A)
    (i j : Option (Fin D.count)) {x : X} (hi : x ∈ D.state i) (hj : x ∈ D.state j) :
    RelativeWord A s (anchoredPath (D.stateAnchor H hEB hInv i hi)
      (D.stateAnchor H hEB hInv j hj) (Path.refl x)) := by
  cases i with
  | none =>
    cases j with
    | none => exact anchoredWord_refl _
    | some j => exact anchoredWord_reverse_refl (D.patch_to_high H hInv j hj hi)
  | some i =>
    cases j with
    | none => exact D.patch_to_high H hInv i hi hj
    | some j => exact D.pair_word H hInv i j hi hj (hm i j)

theorem chosen_segment (hm : ∀ i j, D.pairMark H hInv i j ∈ range A)
    (i : Option (Fin D.count)) {x y : X} (γ : Path x y) (hγ : range γ ⊆ D.state i) :
    RelativeWord A s (anchoredPath (D.chosenAnchor H hEB hInv x)
      (D.chosenAnchor H hEB hInv y) γ) := by
  have hx := hγ ⟨0,γ.source⟩
  have hy := hγ ⟨1,γ.target⟩
  apply anchoredWord_change_anchors
    (D.state_transition H hEB hInv hm _ i (D.mem_chosenState x) hx)
    (D.state_transition H hEB hInv hm i _ hy (D.mem_chosenState y))
  cases i with
  | none =>
    exact H.anchoredWord_on_high γ (fun t => hEB (hγ (mem_range_self t))) (hEB hx) (hEB hy)
  | some i => exact D.patch_word H hInv i γ hx hy hγ

end CompactRelativeCover
end Poincare4D.H1.Handle.I3C
