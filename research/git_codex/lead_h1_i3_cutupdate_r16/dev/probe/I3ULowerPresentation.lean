import I3UMarkedPresentation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc symm_trans trans_symm refl_trans trans_refl)

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def pathIn {Z : Type} [TopologicalSpace Z] {A : Set Z} {a b : A}
    (γ : Path a.val b.val) (hγ : ∀ t, γ t ∈ A) : Path a b :=
  ⟨⟨fun t => ⟨γ t,hγ t⟩,γ.continuous.subtype_mk _⟩,Subtype.ext γ.source,Subtype.ext γ.target⟩

def DiskMarkComparison.toLowerMark {X : Set (W U)} {A : Presentation X} {i : Fin A.count}
    {f : Disk 2 → W U} (C : DiskMarkComparison A i f) : MarkedPath X :=
  let M := A.mark i
  let l : SidePart M.side X := ⟨C.p,C.left.source ▸ C.left_mem 0⟩
  let r : SidePart M.side X := ⟨C.q,C.right.target ▸ C.right_mem 1⟩
  { side := M.side, left := l, right := r,
    path := pathIn C.lower (fun t => (C.compare.map_one_left t) ▸ C.compare_mem (1,t)) }

private theorem word_using_lower_marks {X : Set (W U)} {A : Presentation X}
    {f : Fin A.count → Disk 2 → W U} (C : ∀ i, DiskMarkComparison A i (f i))
    {s : Side} {p q : SidePart s X} {γ : Path (intoTail s X p) (intoTail s X q)}
    (hγ : RelativeWord A.mark s γ) : RelativeWord (fun i => (C i).toLowerMark) s γ := by
  induction hγ with
  | ofSide δ => exact .ofSide δ
  | hom _ h ih => exact .hom ih h
  | reverse _ ih => exact .reverse ih
  | concat _ _ ih₁ ih₂ => exact .concat ih₁ ih₂
  | ofMark i =>
    let M := A.mark i
    let C' := C i
    let p' : SidePart M.side X := ⟨C'.p,C'.left.source ▸ C'.left_mem 0⟩
    let q' : SidePart M.side X := ⟨C'.q,C'.right.target ▸ C'.right_mem 1⟩
    let lo : Path (intoTail M.side X p') (intoTail M.side X q') :=
      pathIn C'.lower (fun t => C'.compare.map_one_left t ▸ C'.compare_mem (1,t))
    let l : Path p' M.left := pathIn C'.left C'.left_mem
    let r : Path M.right q' := pathIn C'.right C'.right_mem
    let e := (intoTail M.side X).continuous
    let a := l.map e
    let b := r.map e
    let H := C'.compare
    have hStart : (((a.trans M.path).trans b).map continuous_subtype_val) =
        ((C'.left.trans (A.ambientMark i)).trans C'.right) := by
      apply Path.ext
      simp only [Path.map_trans]
      rfl
    have hEnd : lo.map continuous_subtype_val = C'.lower := Path.ext rfl
    let F := H.cast hStart.symm hEnd.symm
    have hH : ((a.trans M.path).trans b).Homotopic lo := by
      refine ⟨{ toFun := fun z => ⟨F z,C'.compare_mem z⟩
                continuous_toFun := F.continuous.subtype_mk _
                map_zero_left := fun t => Subtype.ext (F.map_zero_left t)
                map_one_left := fun t => Subtype.ext (F.map_one_left t)
                prop' := fun u t ht => Subtype.ext (F.prop' u t ht) }⟩
    have hRev : ((a.symm.trans lo).trans b.symm).Homotopic M.path := by
      apply Path.Homotopic.Quotient.eq.mp
      have hQ := Path.Homotopic.Quotient.eq.mpr hH
      rw [mk_trans,mk_trans] at hQ
      rw [mk_trans,mk_trans,mk_symm,mk_symm]
      rw [← hQ]
      rw [← trans_assoc (Path.Homotopic.Quotient.mk a).symm,
        ← trans_assoc (Path.Homotopic.Quotient.mk a).symm,symm_trans,refl_trans,
        trans_assoc,trans_symm,trans_refl]
    have hl : a.symm = l.symm.map e := Path.map_symm _ _
    have hr : b.symm = r.symm.map e := Path.map_symm _ _
    apply RelativeWord.hom ?_ hRev
    rw [hl,hr]
    exact .concat (.concat (.ofSide l.symm) (.ofMark i)) (.ofSide r.symm)

/-- The original markings can be replaced by their literal, side-to-side
lower edges, using the actual whiskered comparison in the current tail. -/
def lowerEdgePresentation {X : Set (W U)} (A : Presentation X)
    {f : Fin A.count → Disk 2 → W U} (C : ∀ i, DiskMarkComparison A i (f i)) : Presentation X where
  count := A.count
  mark := fun i => (C i).toLowerMark
  spans := fun s p q γ => word_using_lower_marks C (A.spans s p q γ)

end Poincare4D.H1.Handle.I3U
