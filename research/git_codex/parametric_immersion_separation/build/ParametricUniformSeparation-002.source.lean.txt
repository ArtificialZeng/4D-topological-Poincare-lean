import ParametricLocalEmbedding

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ParametricImmersionSeparation
open ManifoldRelativeImmersion
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Compactness makes the true same-parameter local injectivity neighborhoods
uniform in both parameter and near-diagonal source distance. Empty S is allowed. -/
theorem parametric_uniform_separation
    (β : F→ℂ→X) (S : Set ℂ) (hS : IsCompact S)
    (hjoint : ∀x∈S,ContMDiffAt 𝓘(ℝ, F × ℂ) JFour ∞ (uncurry β) (0,x))
    (himm : ∀x∈S,Injective (mfderiv IPlane JFour (β 0) x))
    (hint : ∀x∈S,JFour.IsInteriorPoint (β 0 x)) :
    ∃ V : Set F, IsOpen V ∧ (0:F)∈V ∧ ∃ ε : ℝ,0<ε ∧
      ∀v∈V,∀x∈S,∀y∈S,dist x y<ε→β v x=β v y→x=y := by
  have hloc : ∀x : S,∃ V : Set F,IsOpen V ∧ (0:F)∈V ∧
      ∃ U : Set ℂ,IsOpen U ∧ (x:ℂ)∈U ∧ ∀v∈V,InjOn (β v) U :=
    fun x=>exists_parameter_source_injectivity_rectangle β x
      (hjoint x x.2) (himm x x.2) (hint x x.2)
  choose V hVo h0V U hUo hxU hlocal using hloc
  have hcover : S⊆⋃x : S,U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover U hUo hcover
  let P : Set F := ⋂i : t,V i.val
  have hPo : IsOpen P := isOpen_iInter_of_finite fun i : t=>hVo i.val
  have h0P : (0:F)∈P := mem_iInter.mpr fun i : t=>h0V i.val
  have hcover' : S⊆⋃i : t,U i.val := by
    intro x hx
    obtain ⟨i,hi,hxUi⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxUi⟩
  obtain ⟨ε,hε,hballs⟩ := lebesgue_number_lemma_of_metric hS (fun i : t=>hUo i.val) hcover'
  refine ⟨P,hPo,h0P,ε,hε,?_⟩
  intro v hv x hx y _hy hxy he
  obtain ⟨i,hi⟩ := hballs x hx
  have hv' : v∈V i.val := mem_iInter.mp hv i
  exact hlocal i.val v hv' (hi (mem_ball_self hε))
    (hi (by simpa only [mem_ball,dist_comm] using hxy)) he

/-- The frozen raw target is discharged without Boundaryless, a local
embedding family, or a successful uniform-separation certificate as input. -/
theorem parametricUniformSeparationTarget_holds : parametricUniformSeparationTarget := by
  intro F _ _ _ X _ _ _ _ β S hS hjoint himm hint
  exact parametric_uniform_separation β S hS hjoint himm hint

end Poincare4D.ParametricImmersionSeparation
