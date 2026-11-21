import I3CAnchorWords
import I3CCompactPathCover
import H1I2R3SidePaths
import DifferentialGeometry.Topology.Homotopy.SquareBoundary

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc symm_trans refl_trans)
local notation "qmk" => Path.Homotopic.Quotient.mk

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {s : Side}

structure HighSideMotion (s : Side) (B : Set X) where
  phase : C(unitInterval × B, X)
  zero : ∀ x : B, phase (0,x) = x.val
  side : ∀ x : B, (phase (1,x)).val ∈ sideSet U s
  fix : ∀ t (x : B), x.val.val ∈ sideSet U s → phase (t,x) = x.val

def highOpen (R : OriginalRealization U) (h : ℕ) (X : Set (W U)) : Set X :=
  {x | R.inputs.level (h + 1) < R.function x.val}

def deepOpen (R : OriginalRealization U) (h : ℕ) (X : Set (W U)) : Set X :=
  {x | R.inputs.level (h + 2) < R.function x.val}

theorem highOpen_isOpen (R : OriginalRealization U) (h : ℕ) (X : Set (W U)) :
    IsOpen (highOpen R h X) :=
  isOpen_lt continuous_const (R.data.smooth.continuous.comp continuous_subtype_val)

theorem deepOpen_isOpen (R : OriginalRealization U) (h : ℕ) (X : Set (W U)) :
    IsOpen (deepOpen R h X) :=
  isOpen_lt continuous_const (R.data.smooth.continuous.comp continuous_subtype_val)

theorem closure_deepOpen_subset_highOpen (R : OriginalRealization U) (h : ℕ) (X : Set (W U)) :
    closure (deepOpen R h X) ⊆ highOpen R h X := by
  have hc : closure (deepOpen R h X) ⊆ {x | R.inputs.level (h+2) ≤ R.function x.val} :=
    closure_minimal (fun x hx => show R.inputs.level (h+2) ≤ R.function x.val from
      le_of_lt (show R.inputs.level (h+2) < R.function x.val from hx))
      (isClosed_le continuous_const (R.data.smooth.continuous.comp continuous_subtype_val))
  exact fun x hx => ((level_strictMono R) (by omega : h + 1 < h + 2)).trans_le (hc hx)

theorem compact_compl_deepOpen (R : OriginalRealization U) (h : ℕ) {X : Set (W U)}
    (hX : IsClosed X) : IsCompact ((deepOpen R h X)ᶜ : Set X) := by
  apply Subtype.isCompact_iff.mpr
  have he : (Subtype.val : X → W U) '' (deepOpen R h X)ᶜ = X ∩ R.exhaustion (h+2) := by
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,by rw [R.exhaustion_eq]; change R.function x.val ≤ R.inputs.level (h+2);
                              exact not_lt.mp (show ¬ R.inputs.level (h+2) < R.function x.val from hx)⟩
    · intro hw
      refine ⟨⟨w,hw.1⟩, ?_, rfl⟩
      have hh := hw.2
      rw [R.exhaustion_eq] at hh
      change ¬ R.inputs.level (h+2) < R.function w
      exact not_lt.mpr (show R.function w ≤ R.inputs.level (h+2) from hh)
  rw [he]
  exact (R.exhaustion.isCompact _).of_isClosed_subset (hX.inter (R.exhaustion.isCompact _).isClosed)
    inter_subset_right

theorem actual_compactRelativeCover (R : OriginalRealization U) (h : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) :
    Nonempty (CompactRelativeCover X (deepOpen R h X)ᶜ (highOpen R h X) (deepOpen R h X)) := by
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  let : LocallyPathConnectedSpace X := neat_locallyPathConnected N
  exact compactRelativeCover_of_compact (compact_compl_deepOpen R h (neat_isClosed N))
    (highOpen_isOpen R h X) (closure_deepOpen_subset_highOpen R h X)
    (fun x _ hO hx => neat_open_paths_agree N x hO hx)

theorem actual_highSideMotion (R : OriginalRealization U) (h : ℕ)
    (hHigh : {x | R.inputs.level h ≤ R.function x} ⊆ X) (s : Side) :
    Nonempty (HighSideMotion s (highOpen R h X)) := by
  let D : C(unitInterval × W U, W U) := match s with
    | .bottom => R.bottom_deformation.toContinuousMap
    | .top => R.top_deformation.toContinuousMap
  have he (a : highOpen R h X) : a.val.val ∉ R.exhaustion (h+1) := by
    rw [R.exhaustion_eq]
    change ¬ R.function a.val.val ≤ R.inputs.level (h+1)
    exact not_le.mpr (show R.inputs.level (h+1) < R.function a.val.val from a.property)
  have hStay (t : unitInterval) (a : highOpen R h X) : D (t,a.val.val) ∈ X := by
    have hn : D (t,a.val.val) ∉ R.exhaustion h := by
      cases s with
      | bottom => exact (R.control h).1 t a.val.val (he a)
      | top => exact (R.control h).2.1 t a.val.val (he a)
    rw [R.exhaustion_eq] at hn
    exact hHigh (show R.inputs.level h ≤ R.function (D (t,a.val.val)) from
      (not_le.mp (show ¬ R.function (D (t,a.val.val)) ≤ R.inputs.level h from hn)).le)
  let H : C(unitInterval × highOpen R h X, X) :=
    ⟨fun z => ⟨D (z.1,z.2.val.val),hStay z.1 z.2⟩,
      (D.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩
  refine ⟨⟨H, ?_, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    cases s with
    | bottom => exact R.bottom_deformation.apply_zero x.val.val
    | top => exact R.top_deformation.apply_zero x.val.val
  · intro x
    change D (1,x.val.val) ∈ sideSet U s
    cases s with
    | bottom =>
      change R.bottom_deformation (1,x.val.val) ∈ sideSet U .bottom
      rw [R.bottom_deformation.apply_one]
      exact sideRetract_mem R .bottom _
    | top =>
      change R.top_deformation (1,x.val.val) ∈ sideSet U .top
      rw [R.top_deformation.apply_one]
      exact sideRetract_mem R .top _
  · intro t x hx
    apply Subtype.ext
    cases s with
    | bottom => exact R.bottom_deformation.eq_fst t hx
    | top => exact R.top_deformation.eq_fst t hx

namespace HighSideMotion

variable {B : Set X} (H : HighSideMotion s B)

def foot (x : B) : SidePart s X :=
  ⟨(H.phase (1,x)).val,(H.phase (1,x)).property,H.side x⟩

def track (x : B) : Path x.val (intoTail s X (H.foot x)) :=
  ⟨⟨fun t => H.phase (t,x),H.phase.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    H.zero x,rfl⟩

def anchor (x : B) : SideAnchor s x.val := ⟨H.foot x,(H.track x).symm⟩

def readPath {x y : X} (γ : Path x y) (hγ : ∀ t, γ t ∈ B) (hx : x ∈ B) (hy : y ∈ B) :
    Path (H.foot ⟨x,hx⟩) (H.foot ⟨y,hy⟩) :=
  ⟨⟨fun t => H.foot ⟨γ t,hγ t⟩, (continuous_subtype_val.comp (H.phase.continuous.comp
    (continuous_const.prodMk (γ.continuous.subtype_mk _)))).subtype_mk _⟩,
    congrArg H.foot (Subtype.ext γ.source), congrArg H.foot (Subtype.ext γ.target)⟩

theorem anchoredPath_homotopic_readPath {x y : X} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ B) (hx : x ∈ B) (hy : y ∈ B) :
    (anchoredPath (H.anchor ⟨x,hx⟩) (H.anchor ⟨y,hy⟩) γ).Homotopic
      ((H.readPath γ hγ hx hy).map (intoTail s X).continuous) := by
  let F : C(unitInterval × unitInterval, X) :=
    H.phase.comp ⟨fun z => (z.1,⟨γ z.2,hγ z.2⟩),
      continuous_fst.prodMk ((γ.continuous.comp continuous_snd).subtype_mk _)⟩
  let δ := (H.readPath γ hγ hx hy).map (intoTail s X).continuous
  let α := H.track ⟨x,hx⟩
  let β := H.track ⟨y,hy⟩
  have hfl (t : unitInterval) : F (t,0) = α t := by
    exact congrArg (fun x : B => H.phase (t,x)) (Subtype.ext γ.source)
  have hfr (t : unitInterval) : F (t,1) = β t := by
    exact congrArg (fun x : B => H.phase (t,x)) (Subtype.ext γ.target)
  have hS := square_boundary_homotopic γ δ α β F
    (fun x => H.zero _) (fun _ => rfl) hfl hfr
  have hEq := Path.Homotopic.Quotient.eq.mpr hS
  rw [mk_trans,mk_trans] at hEq
  apply Path.Homotopic.Quotient.eq.mp
  change qmk (α.symm.trans (γ.trans β.symm.symm)) = qmk δ
  rw [Path.symm_symm,mk_trans,mk_trans,mk_symm,hEq,← trans_assoc,symm_trans,refl_trans]

theorem anchoredWord_on_high {j : ℕ} {A : Fin j → MarkedPath X}
    {x y : X} (γ : Path x y) (hγ : ∀ t, γ t ∈ B) (hx : x ∈ B) (hy : y ∈ B) :
    RelativeWord A s (anchoredPath (H.anchor ⟨x,hx⟩) (H.anchor ⟨y,hy⟩) γ) :=
  .hom (.ofSide (H.readPath γ hγ hx hy)) (H.anchoredPath_homotopic_readPath γ hγ hx hy).symm

end HighSideMotion
end Poincare4D.H1.Handle.I3C
