import AllCommonValueOrder

/-! Actual numerical buffers obtained from the already proved common-band
checkpoint. The empty and singleton value sets need no artificial index. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteCommonCriticalAttachments
open ProperCobordism ProperJointHandles HCAllStrataCriticalValueContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}
variable (F : JointFamily U g f₀ f₁ u v N)

/-- Numerical isolation for the complete all-strata value set; not a crossing,
flow, or local attachment assumption. -/
structure CommonValueBands where
  radius : valueIndex F → ℝ
  positive : ∀ i, 0 < radius i
  inside : ∀ i, Icc (value F i-radius i) (value F i+radius i) ⊆ Ioo u v
  isolate : ∀ i d, d ∈ allCriticalValues F →
    d ∈ Icc (value F i-radius i) (value F i+radius i) → d=value F i

/-- All radii are actually produced from the original regular endpoints.
There is no nonemptiness assumption on the finite value set. -/
def commonValueBands
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v)) :
    CommonValueBands F := by
  classical
  choose ε hε hband hgi hbi hti using
    (fun i : valueIndex F => common_band_checkpoint F hends (value F i) (value_mem F i))
  refine ⟨ε,hε,hband,?_⟩
  intro i d hd hdband
  rcases (exact_membership_checkpoint F d).mp hd with
    ⟨x,-,hcrit,he⟩|⟨x,-,hcrit,he⟩|⟨x,-,hcrit,he⟩
  · exact he.symm.trans (hgi i x (he.symm ▸ hdband) hcrit)
  · exact he.symm.trans (hbi i x (he.symm ▸ hdband) hcrit)
  · exact he.symm.trans (hti i x (he.symm ▸ hdband) hcrit)

/-- One quarter of each real common-band radius; the same original values
remain the centers. These buffers will cap the actual one-value producer. -/
def buffer
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (i : valueIndex F) : ℝ := (commonValueBands F hends).radius i/4

variable {F}
variable (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))

theorem buffer_pos (i : valueIndex F) : 0 < buffer F hends i :=
  div_pos ((commonValueBands F hends).positive i) (by norm_num)

theorem buffer_lower (i : valueIndex F) : u < value F i-buffer F hends i := by
  have hp := (commonValueBands F hends).positive i
  have hi := (commonValueBands F hends).inside i
    (show value F i-(commonValueBands F hends).radius i ∈
      Icc (value F i-(commonValueBands F hends).radius i)
        (value F i+(commonValueBands F hends).radius i) from ⟨le_rfl,by linarith⟩)
  dsimp [buffer]
  linarith [hi.1]

theorem buffer_upper (i : valueIndex F) : value F i+buffer F hends i < v := by
  have hp := (commonValueBands F hends).positive i
  have hi := (commonValueBands F hends).inside i
    (show value F i+(commonValueBands F hends).radius i ∈
      Icc (value F i-(commonValueBands F hends).radius i)
        (value F i+(commonValueBands F hends).radius i) from ⟨by linarith,le_rfl⟩)
  dsimp [buffer]
  linarith [hi.2]

/-- Every pair of ordered buffers is disjoint with a strict regular gap.
The proof uses actual all-strata isolation, not an assumed separation. -/
theorem buffer_separated {i j : valueIndex F} (hij : i<j) :
    value F i+buffer F hends i < value F j-buffer F hends j := by
  let B := commonValueBands F hends
  have hv := value_strictMono F hij
  have hpi := B.positive i
  have hpj := B.positive j
  have hleft : value F i+B.radius i < value F j := by
    by_contra hn
    have hm : value F j ∈ Icc (value F i-B.radius i) (value F i+B.radius i) :=
      ⟨by linarith,le_of_not_gt hn⟩
    have he := B.isolate i (value F j) (value_mem F j) hm
    linarith
  have hright : value F i < value F j-B.radius j := by
    by_contra hn
    have hm : value F i ∈ Icc (value F j-B.radius j) (value F j+B.radius j) :=
      ⟨le_of_not_gt hn,by linarith⟩
    have he := B.isolate j (value F i) (value_mem F i) hm
    linarith
  change value F i+B.radius i/4 < value F j-B.radius j/4
  linarith

/-- A complete numerical packet on the exact original finite value index. -/
theorem buffers_spec :
    (∀ i : valueIndex F, 0 < buffer F hends i) ∧
    (∀ i, u < value F i-buffer F hends i) ∧
    (∀ i, value F i+buffer F hends i < v) ∧
    (∀ i j, i<j → value F i+buffer F hends i < value F j-buffer F hends j) :=
  ⟨buffer_pos hends,buffer_lower hends,buffer_upper hends,fun _ _ => buffer_separated hends⟩

end Poincare4D.FiniteCommonCriticalAttachments

#print axioms Poincare4D.FiniteCommonCriticalAttachments.commonValueBands
#print axioms Poincare4D.FiniteCommonCriticalAttachments.buffer_pos
#print axioms Poincare4D.FiniteCommonCriticalAttachments.buffer_lower
#print axioms Poincare4D.FiniteCommonCriticalAttachments.buffer_upper
#print axioms Poincare4D.FiniteCommonCriticalAttachments.buffer_separated
#print axioms Poincare4D.FiniteCommonCriticalAttachments.buffers_spec
