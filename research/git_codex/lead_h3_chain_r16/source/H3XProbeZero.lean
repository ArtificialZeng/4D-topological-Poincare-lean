import H3XProbeMaster

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H2R5 H2R5PortBridge H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} {T : RawMiddle B.core}

def zeroPass (h : IsEmpty (Handle B.core)) (a : H3aCertificateR3 T) :
    PassNormalization T where
  basis i := LinearEquiv.refl ℤ _
  matching i := by
    letI := no_x3 h i
    letI := no_aIndex h a i
    exact Equiv.equivOfIsEmpty _ _
  delta i _ k := (no_aIndex h a i).false k |>.elim
  descending i k := (no_x3 h i).false k |>.elim
  embedded i k := (no_x3 h i).false k |>.elim

def zeroConfig (h : IsEmpty (Handle B.core)) (a : H3aCertificateR3 T) :
    PostPassConfiguration (zeroPass h a) where
  finite i k := (no_x3 h i).false k |>.elim
  sign i k := (no_x3 h i).false k |>.elim
  sign_unit i k := (no_x3 h i).false k |>.elim
  on_main i k := (no_x3 h i).false k |>.elim
  standard i k := (no_x3 h i).false k |>.elim
  standard_positive i k := (no_x3 h i).false k |>.elim
  coefficient_comparison i _ k := (no_aIndex h a i).false k |>.elim

def zeroPassCertificate (h : IsEmpty (Handle B.core)) (a : H3aCertificateR3 T)
    (F : FlowExportR3 B) :
    HandlePassCertificateR2 (a.toR2 F.flow) (zeroPass h a) (zeroConfig h a) where
  passed i := B.core.raw.Xhandles i
  passedExport := B.Xexport
  three_eq _ := rfl
  two_eq _ := rfl
  middle_eq _ := rfl
  ascending_eq _ _ _ := rfl
  descending_eq i k := (no_x3 h i).false k |>.elim
  boundary_eq i _ j := (h.false (hX2 B.core i j)).elim
  transverse i k := (no_x3 h i).false k |>.elim
  passedD i k := (no_x3 h i).false k |>.elim
  passedD_regular i k := (no_x3 h i).false k |>.elim

theorem frozen_c_on_empty_labels (h : IsEmpty (Handle B.core)) :
    H3cTargetR4 B Q :=
  fun _ a _ _ => ⟨zeroPass h a, zeroConfig h a, zeroPassCertificate h a Q.flowExport,
    fun i k => (no_x3 h i).false k |>.elim⟩

theorem frozen_c_on_master_compare (cmp : H2F.CompareTargetR2 Q) :
    H3cTargetR4 B Q :=
  frozen_c_on_empty_labels (H345.R2.joint_compare_has_no_handles Q cmp)

#print axioms frozen_c_on_master_compare
end Poincare4D.H3X
