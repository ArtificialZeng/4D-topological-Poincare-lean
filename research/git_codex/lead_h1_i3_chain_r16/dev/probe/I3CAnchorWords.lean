import I3CLoopPresentation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc symm_trans refl_trans trans_refl mk_refl)
local notation "qmk" => Path.Homotopic.Quotient.mk

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {s : Side}

structure SideAnchor (s : Side) (x : X) where
  foot : SidePart s X
  walk : Path (intoTail s X foot) x

theorem nonempty_sideAnchor_of_inv2 (hInv : Inv2 X) (s : Side) (x : X) :
    Nonempty (SideAnchor s x) := by
  have hs : EndComponents (sideSet U s) X := by
    cases s
    · exact hInv.1
    · exact hInv.2
  obtain ⟨a,⟨p⟩⟩ := hs.1 x
  exact ⟨⟨⟨a.val.val,a.val.property,a.property⟩,p⟩⟩

def SideAnchor.atSide (x : SidePart s X) : SideAnchor s (intoTail s X x) :=
  ⟨x, Path.refl _⟩

def anchoredPath {x y : X} (a : SideAnchor s x) (b : SideAnchor s y) (p : Path x y) :
    Path (intoTail s X a.foot) (intoTail s X b.foot) :=
  a.walk.trans (p.trans b.walk.symm)

private theorem middle_cancel {A : Type*} [TopologicalSpace A] {a b c : A}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]

theorem anchoredPath_concat {x y z : X} (a : SideAnchor s x) (b : SideAnchor s y) (c : SideAnchor s z)
    (p : Path x y) (q : Path y z) :
    ((anchoredPath a b p).trans (anchoredPath b c q)).Homotopic (anchoredPath a c (p.trans q)) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [anchoredPath, mk_symm, mk_trans, trans_assoc]
  rw [middle_cancel]

theorem anchoredPath_refl {x : X} (a : SideAnchor s x) :
    (anchoredPath a a (Path.refl x)).Homotopic (Path.refl _) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp [anchoredPath, mk_trans, mk_symm, mk_refl, refl_trans, Path.Homotopic.Quotient.trans_symm]

theorem anchoredPath_hom {x y : X} (a : SideAnchor s x) (b : SideAnchor s y)
    {p q : Path x y} (h : p.Homotopic q) :
    (anchoredPath a b p).Homotopic (anchoredPath a b q) :=
  (Path.Homotopic.refl a.walk).hcomp (h.hcomp (Path.Homotopic.refl b.walk.symm))

theorem anchoredPath_reverse {x y : X} (a : SideAnchor s x) (b : SideAnchor s y) (p : Path x y) :
    (anchoredPath a b p).symm.Homotopic (anchoredPath b a p.symm) := by
  rw [anchoredPath, anchoredPath, Path.trans_symm, Path.trans_symm, Path.symm_symm]
  exact Path.Homotopic.trans_assoc _ _ _

variable {j : ℕ} {A : Fin j → MarkedPath X}

theorem anchoredWord_refl {x : X} (a : SideAnchor s x) :
    RelativeWord A s (anchoredPath a a (Path.refl x)) := by
  have h : RelativeWord A s (Path.refl (intoTail s X a.foot)) := by
    have he : (Path.refl a.foot).map (intoTail s X).continuous = Path.refl (intoTail s X a.foot) :=
      Path.ext (funext fun _ => rfl)
    exact he ▸ RelativeWord.ofSide (A := A) (Path.refl a.foot)
  exact .hom h (anchoredPath_refl a).symm

theorem anchoredWord_concat {x y z : X} {p : Path x y} {q : Path y z}
    {a : SideAnchor s x} {b : SideAnchor s y} {c : SideAnchor s z}
    (hp : RelativeWord A s (anchoredPath a b p)) (hq : RelativeWord A s (anchoredPath b c q)) :
    RelativeWord A s (anchoredPath a c (p.trans q)) :=
  .hom (.concat hp hq) (anchoredPath_concat a b c p q)

theorem anchoredWord_change_anchors {x y : X} {p : Path x y}
    {a a' : SideAnchor s x} {b b' : SideAnchor s y}
    (ha : RelativeWord A s (anchoredPath a a' (Path.refl x)))
    (hb : RelativeWord A s (anchoredPath b' b (Path.refl y)))
    (hp : RelativeWord A s (anchoredPath a' b' p)) :
    RelativeWord A s (anchoredPath a b p) := by
  apply RelativeWord.hom (anchoredWord_concat (anchoredWord_concat ha hp) hb)
  exact anchoredPath_hom a b
    (((Path.Homotopic.refl_trans p).hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_refl p))

theorem anchoredWord_reverse_refl {x : X} {a b : SideAnchor s x}
    (h : RelativeWord A s (anchoredPath a b (Path.refl x))) :
    RelativeWord A s (anchoredPath b a (Path.refl x)) := by
  have hr := anchoredPath_reverse a b (Path.refl x)
  rw [Path.refl_symm] at hr
  exact .hom (.reverse h) hr

theorem anchoredWord_to_side {p q : SidePart s X} {γ : Path (intoTail s X p) (intoTail s X q)}
    (h : RelativeWord A s (anchoredPath (SideAnchor.atSide p) (SideAnchor.atSide q) γ)) :
    RelativeWord A s γ := by
  apply RelativeWord.hom h
  change ((Path.refl _).trans (γ.trans (Path.refl _).symm)).Homotopic γ
  rw [Path.refl_symm]
  exact (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl γ)

end Poincare4D.H1.Handle.I3C
