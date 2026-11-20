import I3CHighSideMotion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc refl_trans trans_refl)
local notation "qmk" => Path.Homotopic.Quotient.mk

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {s : Side}
  {B E : Set X} (D : CompactRelativeCover X Eᶜ B E) (H : HighSideMotion s B)

namespace CompactRelativeCover

def center (i : Fin D.count) : X := (D.path_patch i).nonempty.choose

theorem center_mem (i : Fin D.count) : D.center i ∈ D.patch i :=
  (D.path_patch i).nonempty.choose_spec

def localRead (i : Fin D.count) {x : X} (hx : x ∈ D.patch i) :
    Path (D.center i) x :=
  ((D.path_patch i).joinedIn (D.center i) (D.center_mem i) x hx).choose

theorem localRead_range (i : Fin D.count) {x : X} (hx : x ∈ D.patch i) :
    range (D.localRead i hx) ⊆ D.patch i := by
  rintro _ ⟨t,rfl⟩
  exact ((D.path_patch i).joinedIn (D.center i) (D.center_mem i) x hx).choose_spec t

def state : Option (Fin D.count) → Set X := fun i => i.elim E D.patch

theorem state_open (hE : IsOpen E) (i : Option (Fin D.count)) : IsOpen (D.state i) := by
  cases i with
  | none => exact hE
  | some i => exact D.open_patch i

theorem state_covers (x : X) : ∃ i, x ∈ D.state i := by
  by_cases h : x ∈ E
  · exact ⟨none,h⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (D.covers h)
    exact ⟨some i,hi⟩

def chosenState (x : X) : Option (Fin D.count) := (D.state_covers x).choose

theorem mem_chosenState (x : X) : x ∈ D.state (D.chosenState x) :=
  (D.state_covers x).choose_spec

def centerAnchor (hInv : Inv2 X) (i : Fin D.count) : SideAnchor s (D.center i) := by
  classical
  exact if h : (D.patch i ∩ E).Nonempty then H.anchor ⟨_,D.high_overlap i h (D.center_mem i)⟩
    else (nonempty_sideAnchor_of_inv2 hInv s (D.center i)).some

theorem centerAnchor_high (hInv : Inv2 X) (i : Fin D.count) (h : (D.patch i ∩ E).Nonempty) :
    D.centerAnchor H hInv i = H.anchor ⟨_,D.high_overlap i h (D.center_mem i)⟩ := by
  simp [centerAnchor,h]

def patchAnchor (hInv : Inv2 X) (i : Fin D.count) {x : X} (hx : x ∈ D.patch i) :
    SideAnchor s x :=
  ⟨(D.centerAnchor H hInv i).foot,(D.centerAnchor H hInv i).walk.trans (D.localRead i hx)⟩

def stateAnchor (hEB : E ⊆ B) (hInv : Inv2 X) (i : Option (Fin D.count))
    {x : X} (hx : x ∈ D.state i) : SideAnchor s x :=
  match i with
  | none => H.anchor ⟨x,hEB hx⟩
  | some i => D.patchAnchor H hInv i hx

def chosenAnchor (hEB : E ⊆ B) (hInv : Inv2 X) (x : X) : SideAnchor s x :=
  D.stateAnchor H hEB hInv (D.chosenState x) (D.mem_chosenState x)

theorem patch_anchoredPath {x y : X} (hInv : Inv2 X) {i j : Fin D.count}
    (hx : x ∈ D.patch i) (hy : y ∈ D.patch j) (γ : Path x y) :
    (anchoredPath (D.patchAnchor H hInv i hx) (D.patchAnchor H hInv j hy) γ).Homotopic
      (anchoredPath (D.centerAnchor H hInv i) (D.centerAnchor H hInv j)
        ((D.localRead i hx).trans (γ.trans (D.localRead j hy).symm))) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [anchoredPath,patchAnchor,Path.trans_symm,mk_trans,trans_assoc]

variable {n : ℕ} {A : Fin n → MarkedPath X}

theorem patch_word (hInv : Inv2 X) {x y : X} (i : Fin D.count)
    (γ : Path x y) (hx : x ∈ D.patch i) (hy : y ∈ D.patch i) (hγ : range γ ⊆ D.patch i) :
    RelativeWord A s (anchoredPath (D.patchAnchor H hInv i hx) (D.patchAnchor H hInv i hy) γ) := by
  have hi : (D.patch i ∩ D.patch i).Nonempty := ⟨x,hx,hx⟩
  have hAgree : PathsAgreeIn (D.patch i) :=
    PathsAgreeIn.mono (D.pair_agrees i i hi) subset_union_left
  have h := hAgree ((D.localRead i hx).trans (γ.trans (D.localRead i hy).symm))
    (Path.refl _) ?_ ?_
  · exact .hom (anchoredWord_refl (D.centerAnchor H hInv i))
      ((D.patch_anchoredPath H hInv hx hy γ).trans (anchoredPath_hom _ _ h)).symm
  · rw [Path.trans_range,Path.trans_range,Path.symm_range]
    exact union_subset (D.localRead_range i hx) (union_subset hγ (D.localRead_range i hy))
  · rintro _ ⟨_,rfl⟩
    exact D.center_mem i

theorem patch_to_high (hInv : Inv2 X) {x : X} (i : Fin D.count)
    (hx : x ∈ D.patch i) (hxe : x ∈ E) :
    RelativeWord A s (anchoredPath (D.patchAnchor H hInv i hx)
      (H.anchor ⟨x,D.high_overlap i ⟨x,hx,hxe⟩ hx⟩) (Path.refl x)) := by
  let h := D.high_overlap i ⟨x,hx,hxe⟩
  have hw := H.anchoredWord_on_high (A := A) (D.localRead i hx)
    (fun t => h (D.localRead_range i hx (mem_range_self t))) (h (D.center_mem i)) (h hx)
  change RelativeWord A s (anchoredPath (D.patchAnchor H hInv i hx) (H.anchor ⟨x,h hx⟩) (Path.refl x))
  have he := D.centerAnchor_high H hInv i (show (D.patch i ∩ E).Nonempty from ⟨x,hx,hxe⟩)
  unfold patchAnchor
  generalize hec : D.centerAnchor H hInv i = anchor
  rw [hec] at he
  subst anchor
  apply RelativeWord.hom hw
  apply Path.Homotopic.Quotient.eq.mp
  simp only [anchoredPath,mk_trans,trans_assoc,Path.Homotopic.Quotient.mk_refl,refl_trans]

end CompactRelativeCover
end Poincare4D.H1.Handle.I3C
