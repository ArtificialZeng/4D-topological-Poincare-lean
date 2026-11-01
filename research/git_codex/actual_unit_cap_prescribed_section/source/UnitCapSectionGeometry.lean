import UnitCapPrescribedSectionTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapPrescribedSection
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualWhitneyBoundaryFraming ActualDoublePointNormalForm
open ActualGlobalBoundaryTwistInsertion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

lemma inserted_boundary_eq (L : UnitCapIntegerInsertionData E m caller)
    (ha : 0<a) (hcol : ∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) :
    ∀ u : Circle,L.capNew (u : ℂ)=c ((u : ℂ),beta) := by
  intro u
  exact (L.attaching_circle _ u.property).trans (hcol _ (by simpa using ha))

lemma literal_column_native (d : ℂ → X)
    (hb : ∀ u : Circle,d (u : ℂ)=c ((u : ℂ),beta)) (u : Circle) :
    (show EuclideanSpace ℝ (Fin 4) from markedColumn d c beta hb u 0)=
      mfderiv ICoord JFour c ((u : ℂ),beta) (0,(1 : ℂ)) := by
  dsimp [markedColumn]
  rw [transport_apply]
  simp

omit [T2Space X] in
lemma old_column_not_tangent (M : MarkedBoundaryFrame cap c beta) (u : Circle) :
    markedColumn cap c beta M.boundary_eq u 0 ∉ (mfderiv IPlane JFour cap (u : ℂ)).range := by
  intro h
  have hz : (Submodule.Quotient.mk (markedColumn cap c beta M.boundary_eq u 0) :
      ActualImmersionNormalFrame.DiskNormalQuotient cap (u : ℂ))=0 := by
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  have hn := M.sigma.nonzero u
  rw [M.sigma_value u] at hn
  exact hn hz

lemma footprint_circle_coordinates (L : UnitCapIntegerInsertionData E m caller)
    (u : Circle) (hu : (u : ℂ)∈L.sourceChart '' sourceSupport L.eta) :
    ∃ s : ℝ,s∈Icc (0 : ℝ) 1 ∧ (s,0)∈L.V ∧ L.sourceChart (s,0)=(u : ℂ) := by
  obtain ⟨q,hq,hqu⟩ := hu
  have hV := L.support_in hq
  have hb : L.sourceChart q∈sphere (0 : ℂ) 1 := hqu.symm ▸ u.property
  have hzero := (L.source_boundary_iff q hV).mp hb
  have he : q=(q.1,0) := Prod.ext rfl hzero
  refine ⟨q.1,⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,?_,?_⟩
  · exact he ▸ hV
  · exact (congrArg L.sourceChart he).symm.trans hqu

/-- Native derivative identity at the actual plateau point; the source inverse
is the caller's SAME actual PartialDiffeomorph, not an assumed linear model. -/
lemma plateau_native_derivative (L : UnitCapIntegerInsertionData E m caller)
    (q : ActualUnitCapIntegerInsertion.Plane) (hq : q∈L.V) (hv : -L.eta/2<q.2) :
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv IPlane JFour L.capNew (L.sourceChart q))=
    (show ActualUnitCapIntegerInsertion.Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv ActualUnitCapIntegerInsertion.planeModel JFour
        (physicalPatch E L.P.epsilon m) q).comp
    (mfderiv IPlane ActualUnitCapIntegerInsertion.planeModel L.sourceChart.symm (L.sourceChart q)) := by
  have hs := L.V_source hq
  have ht := L.sourceChart.map_source hs
  have hi := L.sourceChart.left_inv hs
  have hpatch := ((L.P.patch_smooth q (L.V_physical hq)).contMDiffAt
    (L.P.open_V.mem_nhds (L.V_physical hq))).mdifferentiableAt (by simp)
  have hpatch0 : MDifferentiableAt ActualUnitCapIntegerInsertion.planeModel JFour
      (physicalPatch E L.P.epsilon m) (L.sourceChart.symm (L.sourceChart q)) := hi.symm ▸ hpatch
  have hg := (L.plateau_germ q hq hv).mfderiv_eq (I := IPlane) (I' := JFour)
  have hnative :
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour L.capNew (L.sourceChart q))=
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour
        ((physicalPatch E L.P.epsilon m) ∘ L.sourceChart.symm) (L.sourceChart q)) := by
    exact hg.trans (by rfl)
  rw [hnative,mfderiv_comp _ hpatch0 (L.sourceChart.symm.mdifferentiableAt (by simp) ht)]
  exact congrArg (fun x : ActualUnitCapIntegerInsertion.Plane =>
    (show ActualUnitCapIntegerInsertion.Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv ActualUnitCapIntegerInsertion.planeModel JFour (physicalPatch E L.P.epsilon m) x).comp
      (mfderiv IPlane ActualUnitCapIntegerInsertion.planeModel L.sourceChart.symm (L.sourceChart q))) hi

lemma plateau_native_range (L : UnitCapIntegerInsertionData E m caller)
    (q : ActualUnitCapIntegerInsertion.Plane) (hq : q∈L.V) (hv : -L.eta/2<q.2) :
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour L.capNew (L.sourceChart q)).range=
    (show ActualUnitCapIntegerInsertion.Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv ActualUnitCapIntegerInsertion.planeModel JFour (physicalPatch E L.P.epsilon m) q).range := by
  have ht := L.sourceChart.map_source (L.V_source hq)
  have hLocal : IsLocalDiffeomorphAt IPlane ActualUnitCapIntegerInsertion.planeModel ∞
      L.sourceChart.symm (L.sourceChart q) := ⟨L.sourceChart.symm,ht,Set.eqOn_refl _ _⟩
  have hsurj := (hLocal.mfderivToContinuousLinearEquiv (by simp)).surjective
  rw [plateau_native_derivative L q hq hv]
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨z,hz⟩ := hsurj w
    exact ⟨z,congrArg (mfderiv ActualUnitCapIntegerInsertion.planeModel JFour
      (physicalPatch E L.P.epsilon m) q) hz⟩

lemma outside_native_derivative (L : UnitCapIntegerInsertionData E m caller)
    (z : ℂ) (hz : z∉L.sourceChart '' sourceSupport L.eta) :
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour L.capNew z)=
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap z) := by
  exact (L.outside_germ z hz).mfderiv_eq.trans (by rfl)
end Poincare4D.ActualUnitCapPrescribedSection
#print axioms Poincare4D.ActualUnitCapPrescribedSection.plateau_native_range
