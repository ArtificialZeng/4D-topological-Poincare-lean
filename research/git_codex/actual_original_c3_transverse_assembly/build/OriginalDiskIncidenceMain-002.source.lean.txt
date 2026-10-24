import OriginalDiskIncidenceTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualThirdCoreTrack

theorem originalDiskIncidenceTarget_holds : originalDiskIncidenceTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let u := (crossingAngles negative).1
  let β := -(crossingAngles negative).2
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  obtain ⟨hq,-,-,f,hcont,hf,hr⟩ := originalDiskSourceTarget_holds T w
  have hb : betaPt negative=β := by
    apply Circle.ext
    have hh := congrArg (fun z : ℂ => -z) (neg_betaPt negative)
    simpa only [β,Circle.coe_neg,neg_neg] using hh
  have hi : OriginalSingleTorusIncidence c u β (truncC3Map T w) (originalHit T w) := by
    have hh := truncC3Map_single_torus_incidence T hT w
    change OriginalSingleTorusIncidence c u (betaPt negative)
      (truncC3Map T w) (originalHit T w) at hh
    rwa [hb] at hh
  refine ⟨f,hcont,hf,hr,?_,?_⟩
  · exact (hf _).trans hi.1
  · intro z hz1 hz2 y he
    obtain ⟨x,rfl⟩ := hq.surjective y
    rw [hf] at he
    obtain ⟨hz,hx⟩ := hi.2 z hz1 hz2 x he
    exact ⟨hz,congrArg (originalDiskGluing T w) hx⟩

/-- Any existing full non-cap ledger transports to THIS descended disk map.
The same original sphere and retained point are used; no new sphere is chosen. -/
theorem originalDisk_retains_noncap_ledger (T : LevelTree) (w : Vertex T 2)
    {Q : Type} (S : Q → ieSet T (T.children 1 w).1) (caps : Set Q) (p : Q)
    (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
    (hf : ∀ x, f (originalDiskGluing T w x) = truncC3Map T w x)
    (hledger : ∀ q y, S q=truncC3Map T w y ∧ q∉caps ↔ q=p ∧ y=originalHit T w) :
    ∀ q y, S q=f y ∧ q∉caps ↔ q=p ∧ y=originalDiskGluing T w (originalHit T w) := by
  intro q y
  obtain ⟨x,rfl⟩ := diskGluing_surjective T w y
  rw [hf, hledger]
  exact and_congr_right fun _ => (originalHit_unique_gluing T w x).symm

/-- Exact frozen consumer. Source-gluing and incidence are internally proved. -/
theorem originalDiskIncidence_exact_consumer :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let := lChartedSpace (ieFamily T (T.children 1 w).1)
    let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    ∃ f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1,
      Continuous f ∧
      (∀ x, f (originalDiskGluing T w x) = truncC3Map T w x) ∧
      range f = range (truncC3Map T w) ∧
      OriginalSingleTorusIncidence (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
        (crossingAngles negative).1 (-(crossingAngles negative).2) f
        (originalDiskGluing T w (originalHit T w)) := originalDiskIncidenceTarget_holds

end Poincare4D.ActualOriginalC3TransverseAssembly
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskIncidenceTarget_holds
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskIncidence_exact_consumer
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalDisk_retains_noncap_ledger
