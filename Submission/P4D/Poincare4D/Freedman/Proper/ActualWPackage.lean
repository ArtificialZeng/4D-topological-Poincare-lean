import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.ActualProperCobordism
import Submission.P4D.Poincare4D.Freedman.Proper.ProperEndTransport
import Submission.P4D.Poincare4D.Freedman.Proper.CappedBoundary
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Submission.P4D.Poincare4D.Endpoints

noncomputable section

/-! The SAME actual W and actual U from round three, now with their derived
contractibility, simple connectivity and SCI. These are conclusions from the
original h,p, not additional geometric certificate fields. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProductConsumer
open Set Metric Topology DifferentialGeometry.Topology
open ProperCobordism
open scoped ContinuousMap Manifold ContDiff
universe u

/-- The two exact proper-end statements on the literal capped subspace.
This abbreviation only shortens the already proved round-three output. -/
def CappedEndEquivalences {P : Type u} [TopologicalSpace P]
    (U : TopologicalSpace.Opens P) : Prop :=
  (∃ (r : C(CappedCylinder (U : Set P),P))
    (L : (r.comp (bottom (U : Set P))).Homotopy (ContinuousMap.id P))
    (R : ((bottom (U : Set P)).comp r).Homotopy (ContinuousMap.id (CappedCylinder (U : Set P)))),
    IsProperMap (bottom (U : Set P)) ∧ IsProperMap r ∧ IsProperMap L ∧ IsProperMap R) ∧
  (∃ (r : C(CappedCylinder (U : Set P),U))
    (L : (r.comp (top (U : Set P))).Homotopy (ContinuousMap.id U))
    (R : ((top (U : Set P)).comp r).Homotopy (ContinuousMap.id (CappedCylinder (U : Set P)))),
    IsProperMap (top (U : Set P)) ∧ IsProperMap r ∧ IsProperMap L ∧ IsProperMap R)

/-- The cap is actually Euclidean: use its constructed partial chart and
the genuine native open-unit-ball homeomorphism. -/
def capHomeomorph {P : Type u} [TopologicalSpace P]
    (U : Set P) (φ : OpenPartialHomeomorph P Euclidean4)
    (hs : φ.source = U) (ht : φ.target = UnitCap Euclidean4) : U ≃ₜ Euclidean4 :=
  (((Homeomorph.setCongr hs.symm).trans φ.toHomeomorphSourceTarget).trans
    (Homeomorph.setCongr ht)).trans (Homeomorph.unitBall (E := Euclidean4)).symm

/-- All topological proper-h-cobordism inputs on the actual original W.
The choice of U and W is exactly the witness produced by round three. -/
theorem exists_actual_W_package
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ U : TopologicalSpace.Opens ({p}ᶜ : Set M), (U : Set ({p}ᶜ : Set M)).Nonempty ∧
      Nonempty (U ≃ₜ Euclidean4) ∧
      ContractibleSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      SimplyConnectedSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      SimplyConnectedAtInfinity (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      CappedEndEquivalences U ∧
      ∃ b : Disk 4 → ({p}ᶜ : Set M), IsClosedEmbedding b ∧ b '' diskInterior 4 = (U : Set ({p}ᶜ : Set M)) := by
  obtain ⟨U,hU,hUn,⟨b,hb,hbU,φ,hφs,hφt⟩,hbottom,htop⟩ :=
    ProperCobordism.exists_actual_proper_capped_cobordism h p
  let Uo : TopologicalSpace.Opens ({p}ᶜ : Set M) := ⟨U,hU⟩
  obtain ⟨r,L,R,hi,hr,hL,hR⟩ := hbottom
  let : ContractibleSpace ({p}ᶜ : Set M) :=
    contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  let e : CappedCylinder U ≃ₕ ({p}ᶜ : Set M) := {
    toFun := r
    invFun := bottom U
    left_inv := ⟨R⟩
    right_inv := ⟨L⟩ }
  have hc : ContractibleSpace (CappedCylinder U) := e.contractibleSpace
  let : ContractibleSpace (CappedCylinder U) := hc
  have hsc : SimplyConnectedSpace (CappedCylinder U) := inferInstance
  have hsci : SimplyConnectedAtInfinity (CappedCylinder U) :=
    ProperEndTransport.simplyConnectedAtInfinity_of_proper_domination r (bottom U) hr hi R hR
      (simplyConnectedAtInfinity_compl_singleton_of_homotopyEquiv_sphere4 h p)
  exact ⟨Uo,hUn,⟨capHomeomorph U φ hφs hφt⟩,hc,hsc,hsci,
    ⟨⟨r,L,R,hi,hr,hL,hR⟩,htop⟩,b,hb,hbU⟩

end Poincare4D.ActualProductConsumer
