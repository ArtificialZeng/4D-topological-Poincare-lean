import ThreeCoreRadialScalars

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalThreeCoreBoundaryRadial
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualOriginalHandleBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε t : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

theorem indexThreeChart_height {k : ℕ} {hk : k≤5}
    (D : MorseChart 5 k hk t fiveModel g) (h : k=3) :
    handleHeight (indexThreeChart D h)=handleHeight D := by
  subst k
  rfl

#print axioms indexThreeChart_height

theorem indexThreeChart_chart {k : ℕ} {hk : k≤5}
    (D : MorseChart 5 k hk t fiveModel g) (h : k=3) :
    (indexThreeChart D h).χ=D.χ := by
  subst k
  rfl

#print axioms indexThreeChart_chart

theorem indexThreeChart_cut_core {k : ℕ} {hk : k≤5}
    (D : MorseChart 5 k hk t fiveModel g) (h : k=3) (d : CutData) (q : CoreDisk) :
    closedHandle D (interiorParameters (n:=5) (k:=k) d
      (threeHandleIndexHomeomorph k h (q,closedCellCenter 2)))=
      handleCore (indexThreeChart D h) (scaledCore d q) := by
  subst k
  change closedHandle D (interiorParameters (n:=5) (k:=3) d (q,closedCellCenter 2))=_
  rw [interiorParameters_core]
  rfl

#print axioms indexThreeChart_cut_core

theorem cutData_three_height (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) :
    (T.d (.inl p)).E=handleHeight (indexThreeChart (F.interior.D p.val) h₃) := by
  rw [T.E_eq]
  change handleHeight (F.interior.D p.val)=_
  exact (indexThreeChart_height _ h₃).symm

#print axioms cutData_three_height

theorem cutData_three_alpha (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) :
    coreAlpha (T.d (.inl p))=
      Real.sqrt (T.δ/handleHeight (indexThreeChart (F.interior.D p.val) h₃)) := by
  unfold coreAlpha
  rw [T.δ_eq,cutData_three_height F T p h₃]

#print axioms cutData_three_alpha

theorem cutCore_point (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) (q : CoreDisk) :
    T.cellMap (.inl p) (threeCellParameters F p h₃ (q,closedCellCenter 2))=
      handleCore (indexThreeChart (F.interior.D p.val) h₃) (scaledCore (T.d (.inl p)) q) := by
  change closedHandle (F.interior.D p.val)
    (interiorParameters (n:=5) (k:=F.interior.k p.val) (T.d (.inl p))
      (threeHandleIndexHomeomorph (F.interior.k p.val) h₃ (q,closedCellCenter 2)))=_
  exact indexThreeChart_cut_core _ h₃ _ q

#print axioms cutCore_point

theorem cutCoreBoundary_value (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₃ : F.interior.k p.val=3) (z : CoreSphere) :
    g (handleCore (indexThreeChart (F.interior.D p.val) h₃)
      (scaledCore (T.d (.inl p)) (source3BoundaryParam z)))=c-T.δ := by
  rw [handleCore_value (indexThreeChart (F.interior.D p.val) h₃)
    (scaledCore (T.d (.inl p)) (source3BoundaryParam z))]
  change g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)*
    ‖(scaledCore (T.d (.inl p)) (source3BoundaryParam z)).val‖^2=c-T.δ
  conv_lhs =>
    arg 1
    rw [p.property]
  change c-handleHeight (indexThreeChart (F.interior.D p.val) h₃)*
    ‖coreAlpha (T.d (.inl p)) • z.val‖^2=c-T.δ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (coreAlpha_pos_lt_one _).1,
    source3_vector_norm,mul_one,←cutData_three_height F T p h₃,coreAlpha_square,T.δ_eq]

#print axioms cutCoreBoundary_value

theorem oldAttaching_core_point [T2Space P]
    (D : MorseChart 5 3 (by decide) t fiveModel g) (z : CoreSphere) :
    (actualAttaching D z).val=handleCore D (source3BoundaryParam z) :=
  (congrArg (fun f : C(CoreSphere,coreLower D) => (f z).val)
    (corePairBoundary_sphere D)).symm

#print axioms oldAttaching_core_point

theorem oldAttaching_value [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (z : CoreSphere) :
    g (actualAttaching (indexThreeChart (F.interior.D p.val) h₃) z).val=
      c-handleHeight (indexThreeChart (F.interior.D p.val) h₃) := by
  rw [oldAttaching_core_point]
  rw [handleCore_value (indexThreeChart (F.interior.D p.val) h₃) (source3BoundaryParam z)]
  change g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)*
    ‖(source3BoundaryParam z).val‖^2=_
  rw [source3BoundaryParam_value,source3_vector_norm,one_pow,mul_one]
  exact congrArg (fun r : ℝ => r-handleHeight (indexThreeChart (F.interior.D p.val) h₃)) p.property

#print axioms oldAttaching_value

/-- The whole OLD core, hence every radial trajectory, lies in the actual
native interior; no small-support region is substituted for that old core. -/
theorem wholeCore_not_original_ends
    (F : JointFamily U g f₀ f₁ u v N)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (q : CoreDisk) :
    handleCore (indexThreeChart (F.interior.D p.val) h₃) q∉range (bottom (U : Set P)) ∧
      handleCore (indexThreeChart (F.interior.D p.val) h₃) q∉range (top (U : Set P)) := by
  let x := handleCore (indexThreeChart (F.interior.D p.val) h₃) q
  have ht : x∈(F.interior.D p.val).χ.target := by
    rw [←indexThreeChart_chart (F.interior.D p.val) h₃]
    exact closedHandle_mem_target (indexThreeChart (F.interior.D p.val) h₃) (q,closedCellCenter 2)
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  have hi : I.IsInteriorPoint x := F.interior.interior p.val x ht
  have hn : x∉range (bottom (U : Set P)) ∪ range (top (U : Set P)) := by
    intro h
    have hb : I.IsBoundaryPoint x := by
      change x∈I.boundary (CappedCylinder (U : Set P))
      rw [CappedBoundary.boundary_eq_ends U]
      exact h
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi hb
  exact ⟨fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩

#print axioms indexThreeChart_height
#print axioms indexThreeChart_chart
#print axioms indexThreeChart_cut_core
#print axioms cutData_three_height
#print axioms cutData_three_alpha
#print axioms cutCore_point
#print axioms cutCoreBoundary_value
#print axioms oldAttaching_core_point
#print axioms oldAttaching_value
#print axioms wholeCore_not_original_ends
end Poincare4D.ActualOriginalThreeCoreBoundaryRadial
