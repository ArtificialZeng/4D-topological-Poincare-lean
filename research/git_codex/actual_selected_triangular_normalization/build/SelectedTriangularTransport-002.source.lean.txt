import SelectedTriangularMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric
open scoped ContDiff Manifold Classical
namespace Poincare4D.ActualSelectedTriangularNormalization
open ActualGlobalSourceNormalization ActualRelativeGermFinite
open ActualPrescribedThickeningNextSpec ManifoldRelativeImmersion

variable {ι κ:Type*} {F:ι→ℝ→Diff} {G:κ→ℝ→Diff}
  {R Q:ι→Set (ℂ × ℂ)} {R' Q':κ→Set (ℂ × ℂ)}
  {S:Set ℂ} {D:Set (ℂ × ℂ)}

theorem secondStageChange_apply (K L:ℝ→Diff) (t:ℝ) (p:ℂ × ℂ) :
    secondStageChange K L t p=K 1 (L t p) := rfl

theorem secondStageChange_inverse (K L:ℝ→Diff) (t:ℝ) (p:ℂ × ℂ) :
    (secondStageChange K L t).symm p=(L t).symm ((K 1).symm p) := rfl

theorem secondStageChange_smooth (Z:FiniteAssembly F R Q S D)
    (A:FiniteAssembly G R' Q' S D) :
    ContDiff ℝ ∞ (fun p:ℝ × (ℂ × ℂ)=>secondStageChange Z.K A.K p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p:ℝ × (ℂ × ℂ)=>(secondStageChange Z.K A.K p.1).symm p.2) := by
  constructor
  · simpa only [secondStageChange_apply,Function.comp_def] using!
      Z.smooth.comp (contDiff_const.prodMk A.smooth)
  · have hZ : ContDiff ℝ ∞ (fun p:ℝ × (ℂ × ℂ)=>(Z.K 1).symm p.2) :=
      Z.smooth_inv.comp (contDiff_const.prodMk contDiff_snd)
    simpa only [secondStageChange_inverse,Function.comp_def] using!
      A.smooth_inv.comp (contDiff_fst.prodMk hZ)

theorem secondStageChange_initial (Z:FiniteAssembly F R Q S D)
    (A:FiniteAssembly G R' Q' S D) : secondStageChange Z.K A.K 0=Z.K 1 := by
  unfold secondStageChange
  rw [A.initial,Diffeomorph.refl_trans]

theorem secondStageChange_preserves (Z:FiniteAssembly F R Q S D)
    (A:FiniteAssembly G R' Q' S D) (t:ℝ) :
    MapsTo (secondStageChange Z.K A.K t) D D ∧
    MapsTo (secondStageChange Z.K A.K t).symm D D :=
  ⟨(Z.preserves 1).1.comp (A.preserves t).1,
    (A.preserves t).2.comp (Z.preserves 1).2⟩

theorem secondStageChange_axis (Z:FiniteAssembly F R Q S D)
    (A:FiniteAssembly G R' Q' S D) (t:ℝ) (z:ℂ) :
    secondStageChange Z.K A.K t (z,0)=(z,0) ∧
    (secondStageChange Z.K A.K t).symm (z,0)=(z,0) := by
  rw [secondStageChange_apply,secondStageChange_inverse,
    (A.axis t z).1,(Z.axis 1 z).1,(Z.axis 1 z).2,(A.axis t z).2]
  exact ⟨rfl,rfl⟩

theorem secondStageChange_frontier (Z:FiniteAssembly F R Q S D)
    (A:FiniteAssembly G R' Q' S D) (t:ℝ) (z:ℂ) (hz:z∈frontier S) (w:ℂ) :
    secondStageChange Z.K A.K t (z,w)=(z,w) ∧
    (secondStageChange Z.K A.K t).symm (z,w)=(z,w) := by
  rw [secondStageChange_apply,secondStageChange_inverse,
    (A.frontier_fixed t z hz w).1,(Z.frontier_fixed 1 z hz w).1,
    (Z.frontier_fixed 1 z hz w).2,(A.frontier_fixed t z hz w).2]
  exact ⟨rfl,rfl⟩

theorem secondStageChange_compact_support (Z:FiniteAssembly F R Q S D)
    (A:FiniteAssembly G R' Q' S D) :
    IsCompact ((⋃ j,Q j) ∪ ⋃ k,Q' k) ∧
    ((⋃ j,Q j) ∪ ⋃ k,Q' k)⊆D ∩ (interior S ×ˢ (univ:Set ℂ)) :=
  ⟨Z.compact_support.union A.compact_support,
    union_subset Z.support_sub A.support_sub⟩

theorem secondStageChange_outside (Z:FiniteAssembly F R Q S D)
    (A:FiniteAssembly G R' Q' S D) (t:ℝ) (p:ℂ × ℂ)
    (hp:p∉((⋃ j,Q j) ∪ ⋃ k,Q' k)) :
    secondStageChange Z.K A.K t p=p ∧ (secondStageChange Z.K A.K t).symm p=p := by
  have h0 : p∉⋃ j,Q j := fun h=>hp (Or.inl h)
  have h1 : p∉⋃ k,Q' k := fun h=>hp (Or.inr h)
  rw [secondStageChange_apply,secondStageChange_inverse,
    (A.outside t p h1).1,(Z.outside 1 p h0).1,
    (Z.outside 1 p h0).2,(A.outside t p h1).2]
  exact ⟨rfl,rfl⟩

/-- One actual open neighborhood of the ENTIRE physical frontier is fixed in
both directions for all real times; compact interior support supplies it. -/
theorem secondStageChange_boundary_germ (Z:FiniteAssembly F R Q S D)
    (A:FiniteAssembly G R' Q' S D) :
    ∃ U:Set (ℂ × ℂ),IsOpen U ∧ frontier S ×ˢ (univ:Set ℂ)⊆U ∧
      ∀ t,EqOn (secondStageChange Z.K A.K t) id U ∧
        EqOn (secondStageChange Z.K A.K t).symm id U := by
  refine ⟨((⋃ j,Q j) ∪ ⋃ k,Q' k)ᶜ,
    (secondStageChange_compact_support Z A).1.isClosed.isOpen_compl,?_,?_⟩
  · intro p hp hq
    exact Set.disjoint_left.mp disjoint_interior_frontier
      ((secondStageChange_compact_support Z A).2 hq).2.1 hp.1
  · intro t
    exact ⟨fun p hp=>(secondStageChange_outside Z A t p hp).1,
      fun p hp=>(secondStageChange_outside Z A t p hp).2⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ→X} {O:Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

theorem secondStageMap_smooth (Tn:PrescribedThickening d S O u)
    (Z:FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (A:FiniteAssembly G R' Q' S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius)) (t:ℝ) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞ (secondStageMap Tn Z.K A.K t)
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius) :=
  Tn.smooth.comp (diffeo_product_smooth (secondStageChange Z.K A.K t)).contMDiffOn
    (secondStageChange_preserves Z A t).1

theorem secondStageMap_rank (Tn:PrescribedThickening d S O u)
    (Z:FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (A:FiniteAssembly G R' Q' S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius)) (t:ℝ)
    (p:ℂ × ℂ) (hp:p∈Tn.omega ×ˢ ball (0:ℂ) Tn.radius) :
    Injective (mfderiv (IPlane.prod IPlane) JFour (secondStageMap Tn Z.K A.K t) p) := by
  have hCp := (secondStageChange_preserves Z A t).1 hp
  have hH : MDifferentiableAt (IPlane.prod IPlane) JFour Tn.H
      (secondStageChange Z.K A.K t p) :=
    (Tn.smooth.contMDiffAt ((Tn.omega_open.prod isOpen_ball).mem_nhds hCp)).mdifferentiableAt (by simp)
  have hC : MDifferentiableAt (IPlane.prod IPlane) (IPlane.prod IPlane)
      (secondStageChange Z.K A.K t) p :=
    (diffeo_product_smooth (secondStageChange Z.K A.K t)).mdifferentiableAt (by simp)
  unfold secondStageMap
  rw [mfderiv_comp p hH hC]
  exact (Tn.rank _ hCp).comp (diffeo_product_rank (secondStageChange Z.K A.K t) p)

theorem secondStageMap_zero (Tn:PrescribedThickening d S O u)
    (Z:FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (A:FiniteAssembly G R' Q' S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (t:ℝ) (z:ℂ) (hz:z∈Tn.omega) : secondStageMap Tn Z.K A.K t (z,0)=d z := by
  change Tn.H (secondStageChange Z.K A.K t (z,0))=d z
  rw [(secondStageChange_axis Z A t z).1,Tn.zero z hz]

theorem secondStageMap_frontier (Tn:PrescribedThickening d S O u)
    (Z:FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (A:FiniteAssembly G R' Q' S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (t:ℝ) (z:ℂ) (hz:z∈frontier S) (w:ℂ) :
    secondStageMap Tn Z.K A.K t (z,w)=Tn.H (z,w) := by
  change Tn.H (secondStageChange Z.K A.K t (z,w))=Tn.H (z,w)
  rw [(secondStageChange_frontier Z A t z hz w).1]

end Poincare4D.ActualSelectedTriangularNormalization
#print axioms Poincare4D.ActualSelectedTriangularNormalization.secondStageChange_boundary_germ
#print axioms Poincare4D.ActualSelectedTriangularNormalization.secondStageMap_rank
