import Poincare4D.BasicTopology
import Poincare4D.PunctureContractibility
import Poincare4D.EndNeighborhoods
import Poincare4D.Endpoints

/-!
consumer: conditional outer-chain reduction of poincare_4d_topological
role: derive the puncture's charted structure and cofinal connected complements,
then apply a recognition function supplied explicitly as a theorem parameter.
This module proves no Euclidean recognition theorem and does not import the
advisory CriticalPath file. The original benchmark remains unproved here.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RecognitionReduction
open Set Metric TopologicalSpace
open scoped ContinuousMap
universe u

/-- A local charted-space value for the puncture. It is a definition rather
than a global instance, so applications can install it using `letI`. -/
@[instance_reducible] def punctureChartedSpace {M:Type u} [TopologicalSpace M] [T1Space M]
    [ChartedSpace Euclidean4 M] (p:M) : ChartedSpace Euclidean4 ({p}ᶜ:Set M) :=
  TopologicalSpace.Opens.instChartedSpace (s:=⟨{p}ᶜ,isOpen_compl_singleton⟩)

/-- The exact cofinal connected-complement condition required below.
No assertion that this condition implies Euclidean recognition is made. -/
def CofinalConnectedComplements (P:Type u) [TopologicalSpace P] : Prop :=
  ∀K:Set P,IsCompact K→∃L:Set P,IsCompact L ∧ K⊆L ∧ IsConnected Lᶜ

/-- This end condition follows directly from the already proved simply
connected complement theorem, under precisely the original M hypotheses. -/
theorem cofinalConnectedComplements_puncture {M:Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h:M≃ₕSphere4) (p:M) : CofinalConnectedComplements ({p}ᶜ:Set M) := by
  intro K hK
  obtain ⟨L,hL,hKL,hsc⟩:=exists_compact_superset_simplyConnected_compl h p K hK
  exact ⟨L,hL,hKL,hsc.isPathConnected.isConnected⟩

/-- A genuine conditional reduction. Recognition is an explicit function
parameter; it is not proved or installed as a new logical primitive.
All additional hypotheses at its puncture application are derived here. -/
theorem poincare_4d_topological_of_recognition
    (recognition:∀(P:Type u) [TopologicalSpace P] [T2Space P]
      [SecondCountableTopology P] [ChartedSpace Euclidean4 P] [ContractibleSpace P],
      SimplyConnectedAtInfinity P→CofinalConnectedComplements P→Nonempty (P≃ₜEuclidean4))
    {M:Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h:M≃ₕSphere4) : Nonempty (M≃ₜSphere4) := by
  let :CompactSpace M:=compactSpace_of_homotopyEquiv_sphere4 h
  let :SecondCountableTopology M:=secondCountableTopology_of_homotopyEquiv_sphere4 h
  let q:Sphere4:=⟨EuclideanSpace.single 0 1,by simp⟩
  let p:M:=h.symm q
  let :ChartedSpace Euclidean4 ({p}ᶜ:Set M):=punctureChartedSpace p
  let :ContractibleSpace ({p}ᶜ:Set M):=
    contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  obtain ⟨e⟩:=recognition ({p}ᶜ:Set M)
    (simplyConnectedAtInfinity_compl_singleton_of_homotopyEquiv_sphere4 h p)
    (cofinalConnectedComplements_puncture h p)
  exact nonempty_homeomorph_sphere_of_euclidean_puncture p e

end Poincare4D.RecognitionReduction
