import SelectedGermGlobalMain
import NativeSourceAdapter

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeGermFinite
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms

theorem exact_finite_germ_assembly_raw :
  ∀ (ι : Type) [Fintype ι] (F : ι → ℝ → Diff)
    (R Q : ι → Set (ℂ × ℂ)) (S : Set ℂ) (D : Set (ℂ × ℂ)),
    (∀ j,ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => F j q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (F j q.1).symm q.2)) →
    (∀ j,F j 0=Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞) →
    (∀ j,IsCompact (Q j)) → (∀ j,Q j⊆R j) →
    (∀ j,R j⊆D ∩ (interior S ×ˢ (univ : Set ℂ))) →
    Pairwise (fun j k => Disjoint (R j) (R k)) →
    (∀ j t p,p∉Q j → F j t p=p ∧ (F j t).symm p=p) →
    (∀ j t z,F j t (z,0)=(z,0) ∧ (F j t).symm (z,0)=(z,0)) →
    Nonempty (FiniteAssembly F R Q S D) := finiteGermAssemblyTarget_holds

theorem exact_selected_same_J_global_raw :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) (O : Set ℂ)
    (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (δ ρ:ℝ), 0<δ → 0<ρ → ρ<Tn.radius →
    (∀ i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S ∧
      sourceClosedBall i.val.val.2 δ⊆interior S) →
    ∀ J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ,
    ∃ a b ε:ℝ,0<a ∧ a≤δ ∧ 0<b ∧ b≤ρ ∧ 0<ε ∧
    ∃ N : ∀ k:BranchLabel P,
      BranchGermExtension (selectedBranch Tn P J k) (branchCenter k) S a b,
    ∃ Z : FiniteAssembly (fun k=>translatedFamily (N k))
      (fun k=>shift (branchCenter k) '' branchRoom a b)
      (fun k=>shift (branchCenter k) '' (N k).Q) S
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    (∀ k,ε<(N k).epsilon) ∧
    Pairwise (fun k l:BranchLabel P => Disjoint
      (shift (branchCenter k) '' branchRoom a b)
      (shift (branchCenter l) '' branchRoom a b)) ∧
    (∀ k t p,p∈branchRoom a b →
      Tn.H (Z.K t (shift (branchCenter k) p))=
        Tn.H (shift (branchCenter k) ((N k).D t p))) ∧
    (∀ k p,p∈branchCore ε →
      Z.K 1 (shift (branchCenter k) p)=
        shift (branchCenter k) (selectedBranch Tn P J k p)) ∧
    (∀ i p,p∈branchCore ε →
      Tn.H (Z.K 1 (shift i.val.val.1 p))=
        H0 (P.normal_form i) ((J i).left_jet.change.Lambda p)) ∧
    (∀ i p,p∈branchCore ε →
      Tn.H (Z.K 1 (shift i.val.val.2 p))=
        H1 (P.normal_form i) ((J i).right_jet.change.Lambda p)) := selectedSameJGermGlobalTarget_holds

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

/-- The new native map is explicitly H precomposed with K, not the old H. -/
def newMap (Tn : PrescribedThickening d S O u) (K : ℝ→Diff) (t:ℝ) : (ℂ × ℂ)→X :=
  Tn.H ∘ K t

theorem newMap_smooth {ι:Type*} {F : ι→ℝ→Diff} {R Q : ι→Set (ℂ × ℂ)}
    (Tn : PrescribedThickening d S O u)
    (A : FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius)) (t:ℝ) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞ (newMap Tn A.K t)
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius) :=
  Tn.smooth.comp (diffeo_product_smooth (A.K t)).contMDiffOn (A.preserves t).1

theorem newMap_rank {ι:Type*} {F : ι→ℝ→Diff} {R Q : ι→Set (ℂ × ℂ)}
    (Tn : PrescribedThickening d S O u)
    (A : FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius)) (t:ℝ)
    (p:ℂ × ℂ) (hp:p∈Tn.omega ×ˢ ball (0:ℂ) Tn.radius) :
    Injective (mfderiv (IPlane.prod IPlane) JFour (newMap Tn A.K t) p) := by
  have hKp := (A.preserves t).1 hp
  have hH : MDifferentiableAt (IPlane.prod IPlane) JFour Tn.H (A.K t p) :=
    (Tn.smooth.contMDiffAt ((Tn.omega_open.prod isOpen_ball).mem_nhds hKp)).mdifferentiableAt (by simp)
  have hK : MDifferentiableAt (IPlane.prod IPlane) (IPlane.prod IPlane) (A.K t) p :=
    (diffeo_product_smooth (A.K t)).mdifferentiableAt (by simp)
  unfold newMap
  rw [mfderiv_comp p hH hK]
  exact (Tn.rank _ hKp).comp (diffeo_product_rank (A.K t) p)

theorem newMap_zero {ι:Type*} {F : ι→ℝ→Diff} {R Q : ι→Set (ℂ × ℂ)}
    (Tn : PrescribedThickening d S O u)
    (A : FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (t:ℝ) (z:ℂ) (hz:z∈Tn.omega) : newMap Tn A.K t (z,0)=d z := by
  change Tn.H (A.K t (z,0))=d z
  rw [(A.axis t z).1,Tn.zero z hz]

end Poincare4D.ActualRelativeGermFinite
#print axioms Poincare4D.ActualRelativeGermFinite.exact_selected_same_J_global_raw
#print axioms Poincare4D.ActualRelativeGermFinite.newMap_rank
