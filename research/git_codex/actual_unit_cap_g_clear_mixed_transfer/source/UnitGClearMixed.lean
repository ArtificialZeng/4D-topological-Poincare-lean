import UnitGClearRoom

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapGClearMixedTransfer
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {O : Set X}
  {E : PolarRoom cap c theta0 beta a O} {m : ℤ} {caller : ℝ}

/-- The OLD baseline at every actual patch-domain source is in SAME O. -/
theorem old_patch_mem (L : UnitCapIntegerInsertionData E m caller)
    {x : ℂ} (hx : x∈L.sourceChart '' L.V) : cap x∈O := by
  obtain ⟨q,hq,rfl⟩ := hx
  rw [←L.baseline q hq]
  exact (L.P.values_U q (L.V_physical hq)).2

/-- The TRUE new cutoff value, through the SAME actual source inverse. -/
theorem new_patch_mem (L : UnitCapIntegerInsertionData E m caller)
    {x : ℂ} (hx : x∈L.sourceChart '' L.V) : L.capNew x∈O := by
  obtain ⟨q,hq,rfl⟩ := hx
  rw [L.paste_formula,ite_eq_left (mem_image_of_mem L.sourceChart hq)]
  have hi : L.sourceChart.symm.toPartialEquiv (L.sourceChart.toPartialEquiv q)=q :=
    L.sourceChart.toPartialEquiv.left_inv (L.V_source hq)
  rw [hi]
  exact L.cut_values_U q hq

/-- Every OLD or NEW mixed source lies outside the entire open patch image,
not merely outside the model rectangle or a selected finite index set. -/
theorem mixed_source_outside (L : UnitCapIntegerInsertionData E m caller)
    (hclear : Disjoint O (g '' C)) {x : ℂ}
    (hx : cap x∈g '' C ∨ L.capNew x∈g '' C) : x∉L.sourceChart '' L.V := by
  intro hpatch
  rcases hx with hold | hnew
  · exact disjoint_left.mp hclear (old_patch_mem L hpatch) hold
  · exact disjoint_left.mp hclear (new_patch_mem L hpatch) hnew

/-- SAME compact footprint and genuine old equality germ at every actual
mixed source, with no successful derivative/germ hypothesis. -/
theorem mixed_source_germ (L : UnitCapIntegerInsertionData E m caller)
    (hclear : Disjoint O (g '' C)) {x : ℂ}
    (hx : cap x∈g '' C ∨ L.capNew x∈g '' C) : L.capNew=ᶠ[𝓝 x] cap := by
  apply L.outside_germ
  intro hfoot
  exact mixed_source_outside L hclear hx (L.footprint_inside hfoot)

theorem mixed_collision_iff (L : UnitCapIntegerInsertionData E m caller)
    (hclear : Disjoint O (g '' C)) (x y : ℂ) (hy : y∈C) :
    L.capNew x=g y ↔ cap x=g y := by
  constructor
  · intro hnew
    have hmem : L.capNew x∈g '' C := ⟨y,hy,hnew.symm⟩
    have he := (mixed_source_germ L hclear (Or.inr hmem)).self_of_nhds
    exact he.symm.trans hnew
  · intro hold
    have hmem : cap x∈g '' C := ⟨y,hy,hold.symm⟩
    have he := (mixed_source_germ L hclear (Or.inl hmem)).self_of_nhds
    exact he.trans hold

/-- Literal entire mixed source-pair set, preserving BOTH source parameters. -/
theorem mixed_pair_set_eq (L : UnitCapIntegerInsertionData E m caller)
    (hclear : Disjoint O (g '' C)) :
    {p : ℂ × ℂ | p.1∈closedBall (0 : ℂ) 1 ∧ p.2∈C ∧ L.capNew p.1=g p.2}=
      {p : ℂ × ℂ | p.1∈closedBall (0 : ℂ) 1 ∧ p.2∈C ∧ cap p.1=g p.2} := by
  ext p
  constructor
  · rintro ⟨hx,hy,h⟩
    exact ⟨hx,hy,(mixed_collision_iff L hclear p.1 p.2 hy).mp h⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨hx,hy,(mixed_collision_iff L hclear p.1 p.2 hy).mpr h⟩

/-- Actual native mfderiv equality at each genuine mixed source, induced by
the real equality germ. No assigned operator or determinant sign is used. -/
theorem mixed_native_derivative (L : UnitCapIntegerInsertionData E m caller)
    (hclear : Disjoint O (g '' C)) {x : ℂ}
    (hx : cap x∈g '' C ∨ L.capNew x∈g '' C) :
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour L.capNew x)=
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap x) := by
  exact (mixed_source_germ L hclear hx).mfderiv_eq.trans (by rfl)

theorem unitGClearMixedTransferTarget_holds : unitGClearMixedTransferTarget (X := X) := by
  intro cap g C c theta0 beta a O E m caller L hclear
  exact ⟨fun x _ y hy=>mixed_collision_iff L hclear x y hy,
    fun _ _ hx=>mixed_source_germ L hclear hx⟩
end Poincare4D.ActualUnitCapGClearMixedTransfer
#print axioms Poincare4D.ActualUnitCapGClearMixedTransfer.unitGClearMixedTransferTarget_holds
#print axioms Poincare4D.ActualUnitCapGClearMixedTransfer.mixed_native_derivative
