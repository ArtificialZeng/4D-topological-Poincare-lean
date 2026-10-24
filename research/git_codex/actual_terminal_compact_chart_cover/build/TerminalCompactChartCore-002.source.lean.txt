import TerminalCompactChartTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalCompactChartCover
open Set Topology unitInterval GlobalSelfPlumbing
open DifferentialGeometry.Topology FiniteOrientationTransitions

private def chartCode {n : ℕ} : ChartIndex n → Option (Fin n ⊕ FiniteKinkPorts.Label n)
  | .localPiece k => some (.inl k)
  | .outside => none
  | .seam a => some (.inr a)

theorem finite_chartIndex (n : ℕ) : Finite (ChartIndex n) :=
  Finite.of_injective chartCode (by
    intro i j h
    cases i <;> cases j <;> simp_all [chartCode])

theorem nativeBand_continuous {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I) :
    Continuous (nativeBand sign k r s) :=
  (FiniteKinkRetraction.continuous_homotopyFun sign).comp
    ((unitInterval.continuous_symm.comp ((Icc.continuous_convexComb r s).comp
      continuous_snd)).prodMk ((ExplicitFiniteGeneratorTubes.coreCircle sign k).continuous.comp
        continuous_fst))

/-- Compact refinement in the ORIGINAL charts. The final native theorem discharges
the explicit interior premise using the independent original-ray producer. -/
theorem compact_chart_cover {n : ℕ} (sign : Fin n → Bool)
    (f : Parameters → FiniteKinkPlumbing.Space sign) (hf : Continuous f)
    (hinterior : ∀ p, f p ∉ FiniteKinkBoundary.boundarySet sign) :
    ∃ (D : ChartIndex n → Set Parameters)
      (b : ∀ i : ChartIndex n, D i → sourceSet i),
      (⋃ i, D i) = univ ∧
      (∀ i, IsCompact (D i) ∧ Continuous (b i) ∧
        ∀ p : D i, chartMap sign i (b i p) = f p) := by
  classical
  let _ := finite_chartIndex n
  let U : ChartIndex n → Set Parameters := fun i => f ⁻¹' range (chartMap sign i)
  have hU : ∀ i, IsOpen (U i) := fun i =>
    (isOpenEmbedding_chartMap sign i).isOpen_range.preimage hf
  have hcover : (⋃ i, U i) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨i,hi⟩ := exists_chartMap sign (f p) (hinterior p)
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨D,hD,hclosed,hsub⟩ := exists_iUnion_eq_closed_subset hU
    (fun _ => Set.toFinite _) hcover
  let e := fun i => (isOpenEmbedding_chartMap sign i).isEmbedding.toHomeomorph
  let g : ∀ i : ChartIndex n, D i → range (chartMap sign i) :=
    fun i p => ⟨f p,hsub i p.property⟩
  let b : ∀ i : ChartIndex n, D i → sourceSet i := fun i p => (e i).symm (g i p)
  refine ⟨D,b,hD,fun i => ⟨(hclosed i).isCompact,?_,?_⟩⟩
  · exact (e i).symm.continuous.comp ((hf.comp continuous_subtype_val).subtype_mk _)
  · intro p
    exact congrArg Subtype.val ((e i).apply_symm_apply (g i p))

end Poincare4D.ActualTerminalCompactChartCover
