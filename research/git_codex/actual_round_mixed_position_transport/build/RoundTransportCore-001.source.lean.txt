import RoundTransportDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualRoundMixedTransport
open ManifoldRelativeImmersion WholeWhitneyCollar ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualNativeDualClearingNext ActualRoundLensSource

theorem roundMixedTransportTarget_holds : roundMixedTransportTarget := by
  intro X _ _ _ _ β f hβ hr hp hm hround α hc hs he ha
  obtain ⟨_,h,hh,hi⟩ := hround
  have hn {z : ℂ} (hz : z ∉ roundExceptionSet (roundDiskMap β α)) :
      z ∉ roundCorners := fun hh => hz (Or.inl hh)
  refine ⟨hβ.continuous.comp (planeCoordinates.symm.continuous.comp hc),
    finite_round_exceptions h hh α he β hp,
    (round_disk_smooth β hβ α hs).mono (fun z hz => hn hz), ?_,
    finite_round_hits h hh hi α he β f hm,
    round_hits_avoid_exceptions h hh hi α he β f hm⟩
  intro z hz hzE
  refine ⟨?_,round_unique_off_exceptions α β hz hzE⟩
  rw [round_disk_derivative β hβ α hs z (hn hzE)]
  exact (hr _ (source_mem h hh α he z hz)).comp
    (round_source_rank α hs z (hn hzE) (ha z hz (hn hzE)))

end Poincare4D.ActualRoundMixedTransport
#print axioms Poincare4D.ActualRoundMixedTransport.roundMixedTransportTarget_holds
