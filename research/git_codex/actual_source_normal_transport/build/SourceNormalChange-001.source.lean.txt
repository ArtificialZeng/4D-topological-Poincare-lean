import SourceNormalColumns
import NativeSourceAdapter
import FrameThickeningColumns
import FrameThickeningQuotient

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSourceNormalTransport
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSupportedPlumbingIsotopy ActualSelectedPrescribedSigns
open ActualRelativeGermFinite ActualGlobalSourceNormalization ActualDoublePointPlumbing


open ActualSourceNormalTransportSpec ActualFrameFromThickening ActualDoublePointNormalForm
open CoreReembedding.WhitneyGeneralPosition ActualImmersedNormalThickening
set_option linter.style.haveILetI false

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ→X} {S : Set ℂ}

/-- Compactly supported source diffeomorphisms preserve any domain containing
their support in both directions. The domain here is the actual clipped F domain. -/
theorem support_preserves_domain (K : Diff) (Q D : Set (ℂ × ℂ))
    (hQD : Q⊆D) (hout : ∀ p,p∉Q → K p=p ∧ K.symm p=p) :
    MapsTo K D D ∧ MapsTo K.symm D D := by
  constructor
  · intro p hp
    by_cases hq : K p∈Q
    · exact hQD hq
    · have he : K p=p := by
        calc
          K p=K.symm (K p) := (hout _ hq).2.symm
          _=p := K.symm_apply_apply p
      rw [he]
      exact hp
  · intro p hp
    by_cases hq : K.symm p∈Q
    · exact hQD hq
    · have he : K.symm p=p := by
        calc
          K.symm p=K (K.symm p) := (hout _ hq).1.symm
          _=p := K.apply_symm_apply p
      rw [he]
      exact hp

/-- Actual native smoothness, rank and zero section on the exact original domain. -/
theorem source_change_native (F : FreeImmersion d S) (K : Diff) (Q : Set (ℂ × ℂ))
    (hQD : Q⊆F.Omega ×ˢ ball (0:ℂ) F.rho)
    (hout : ∀ p,p∉Q → K p=p ∧ K.symm p=p)
    (haxis : ∀ z:ℂ,K (z,0)=(z,0)) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞ (F.H ∘ K) (F.Omega ×ˢ ball (0:ℂ) F.rho) ∧
    (∀ z∈F.Omega,(F.H ∘ K) (z,0)=d z) ∧
    (∀ p∈F.Omega ×ˢ ball (0:ℂ) F.rho,
      Injective (mfderiv (IPlane.prod IPlane) JFour (F.H ∘ K) p)) := by
  have hpres := support_preserves_domain K Q _ hQD hout
  refine ⟨F.smooth.comp (diffeo_product_smooth K).contMDiffOn hpres.1,?_,?_⟩
  · intro z hz
    change F.H (K (z,0))=d z
    rw [haxis,F.zero z hz]
  · intro p hp
    have hKp := hpres.1 hp
    have hH : MDifferentiableAt (IPlane.prod IPlane) JFour F.H (K p) :=
      (F.smooth.contMDiffAt ((F.open_Omega.prod isOpen_ball).mem_nhds hKp)).mdifferentiableAt (by simp)
    have hK : MDifferentiableAt (IPlane.prod IPlane) (IPlane.prod IPlane) K p :=
      (diffeo_product_smooth K).mdifferentiableAt (by simp)
    rw [mfderiv_comp p hH hK]
    exact (F.rank _ hKp).comp (diffeo_product_rank K p)

/-- The full support projection gives an open whole-frontier cylinder on which
both source maps are literally identity. -/
theorem support_frontier_room (F : FreeImmersion d S) (K : Diff) (Q : Set (ℂ × ℂ))
    (hQ : IsCompact Q) (hQS : Q⊆interior S ×ˢ (univ:Set ℂ))
    (hout : ∀ p,p∉Q → K p=p ∧ K.symm p=p) :
    ∃ V:Set ℂ,IsOpen V ∧ frontier S∩F.Omega⊆V ∧ V⊆F.Omega ∧
      (∀ z∈V,∀ w:ℂ,K (z,w)=(z,w) ∧ K.symm (z,w)=(z,w)) := by
  let V := F.Omega \ (Prod.fst '' Q)
  have hclosed : IsClosed (Prod.fst '' Q) := (hQ.image continuous_fst).isClosed
  have hV : IsOpen V := F.open_Omega.sdiff hclosed
  refine ⟨V,hV,?_,sdiff_subset,?_⟩
  · intro z hz
    refine ⟨hz.2,?_⟩
    rintro ⟨p,hp,he⟩
    have hi := (hQS hp).1
    rw [he] at hi
    exact Set.disjoint_left.mp disjoint_interior_frontier hi hz.1
  · intro z hz w
    apply hout
    intro hp
    exact hz.2 ⟨(z,w),hp,rfl⟩

end Poincare4D.ActualSourceNormalTransport
