import I3UMarkComparison
import I3UCutChecks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc symm_trans trans_symm refl_trans trans_refl)

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3DiskSource I3AttachingCircle

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem homotopy_subtype {Y : Type} [TopologicalSpace Y] {A : Set Y} {p q : A}
    {l r : Path p q}
    (H : (l.map continuous_subtype_val).Homotopy (r.map continuous_subtype_val))
    (hH : ∀ z, H z ∈ A) : l.Homotopic r := by
  refine ⟨{
    toFun := fun z => ⟨H z,hH z⟩
    continuous_toFun := H.continuous.subtype_mk _
    map_zero_left := fun t => Subtype.ext (H.map_zero_left t)
    map_one_left := fun t => Subtype.ext (H.map_one_left t)
    prop' := fun u t ht => Subtype.ext (H.prop' u t ht) }⟩

private abbrev diskIso : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr

/-- A retained read and its lower comparison give the side relation for
the mark. The disk quotient supplies the entire intervening homotopy. -/
theorem retained_marked_read_relation {X : Set (W U)} {N : NeatFrontier U X}
    {A : Presentation X} {i : Fin A.count} {f : Disk 2 → W U}
    (C : DiskMarkComparison A i f) (D : ExchangeBoundaryMark N (A.mark i).side f)
    (hF : ContinuousOn f cutDisk) (hX : MapsTo f cutDisk X) :
    ∃ δ : Path (A.mark i).left (A.mark i).right,
      (A.mark i).path.Homotopic (δ.map (intoTail (A.mark i).side X).continuous) := by
  let M := A.mark i
  let F (z : ClosedDisk) := f (diskIso z.val)
  have hFc : Continuous F := continuousOn_iff_continuous_domRestrict.mp
    (hF.comp diskIso.continuous.continuousOn (DGP.diskMap diskIso))
  have hTip (t : unitInterval) (ht : t = 0 ∨ t = 1) :
      upperSemicircle t = lowerSemicircle t :=
    (diskQuotient_eq_iff (1,t) (0,t)).mpr ⟨rfl,Or.inr (by simpa using ht)⟩
  let u : Path C.p C.q :=
    ⟨⟨fun t => F (upperSemicircle t),hFc.comp upperSemicircle.continuous⟩,
      (congrArg F (hTip 0 (Or.inl rfl))).trans ((C.read_lower 0).symm.trans C.lower.source),
      (congrArg F (hTip 1 (Or.inr rfl))).trans ((C.read_lower 1).symm.trans C.lower.target)⟩
  have hu (t : unitInterval) : u t ∈ X ∩ sideSet U M.side :=
    ⟨hX (DGP.diskMap diskIso (upperSemicircle t).property),
      by change f (diskIso (upperSemicircle t).val) ∈ sideSet U M.side
         rw [D.upper_exact t]
         exact D.upper_side (longitude t).property⟩
  let H : C.lower.Homotopy u := {
    toFun := F ∘ diskQuotient
    continuous_toFun := hFc.comp diskQuotient.continuous
    map_zero_left := fun t => (C.read_lower t).symm
    map_one_left := fun _ => rfl
    prop' := by
      intro v t ht
      have he := (diskQuotient_eq_iff (v,t) (0,t)).mpr ⟨rfl,Or.inr (by simpa using ht)⟩
      exact (congrArg F he).trans (C.read_lower t).symm }
  let T := C.compare.trans H
  have hT : ∀ z, T z ∈ X :=
    I3Collar.trans_mem _ _ C.compare_mem
      (fun z => hX (DGP.diskMap diskIso (diskQuotient z).property))
  let p' : SidePart M.side X := ⟨C.p,C.left.source ▸ C.left_mem 0⟩
  let q' : SidePart M.side X := ⟨C.q,C.right.target ▸ C.right_mem 1⟩
  let l : Path p' M.left :=
    ⟨⟨fun t => ⟨C.left t,C.left_mem t⟩,C.left.continuous.subtype_mk _⟩,
      Subtype.ext C.left.source,Subtype.ext C.left.target⟩
  let r : Path M.right q' :=
    ⟨⟨fun t => ⟨C.right t,C.right_mem t⟩,C.right.continuous.subtype_mk _⟩,
      Subtype.ext C.right.source,Subtype.ext C.right.target⟩
  let up : Path p' q' :=
    ⟨⟨fun t => ⟨u t,hu t⟩,u.continuous.subtype_mk _⟩,
      Subtype.ext u.source,Subtype.ext u.target⟩
  let e := (intoTail M.side X).continuous
  let ls := l.map e
  let rs := r.map e
  let us := up.map e
  have hStart : (((ls.trans M.path).trans rs).map continuous_subtype_val) =
      ((C.left.trans (A.ambientMark i)).trans C.right) := by
    apply Path.ext
    simp only [Path.map_trans]
    rfl
  have hEnd : us.map continuous_subtype_val = u := Path.ext (funext (fun _ => rfl))
  have hHom : ((ls.trans M.path).trans rs).Homotopic us :=
    homotopy_subtype (T.cast hStart.symm hEnd.symm) hT
  let out := (l.symm.trans up).trans r.symm
  refine ⟨out,?_⟩
  have hq : Path.Homotopic.Quotient.mk ((ls.trans M.path).trans rs) =
      Path.Homotopic.Quotient.mk us := Quotient.sound hHom
  apply Path.Homotopic.Quotient.eq.mp
  change Path.Homotopic.Quotient.mk M.path = Path.Homotopic.Quotient.mk (out.map e)
  unfold out
  rw [Path.map_trans,Path.map_trans,← Path.map_symm,← Path.map_symm]
  change Path.Homotopic.Quotient.mk M.path =
    Path.Homotopic.Quotient.mk ((ls.symm.trans us).trans rs.symm)
  simp only [mk_trans,mk_symm] at hq ⊢
  rw [← hq]
  rw [← trans_assoc (Path.Homotopic.Quotient.mk ls).symm,
    ← trans_assoc (Path.Homotopic.Quotient.mk ls).symm,symm_trans,refl_trans,
    trans_assoc,trans_symm,trans_refl]

end Poincare4D.H1.Handle.I3U
