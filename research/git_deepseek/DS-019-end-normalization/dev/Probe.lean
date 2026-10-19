import EndCenterControl
import OriginalCenterCompression

noncomputable section
set_option autoImplicit false
open Set Metric Topology

example {M : Type*} [MetricSpace M] [CompactSpace M]
    (u : DSEndCenterControl.E4 → M) (hu : Topology.IsOpenEmbedding u)
    [ChartedSpace DSEndCenterControl.E4 ({u 0}ᶜ : Set M)]
    [ContractibleSpace ({u 0}ᶜ : Set M)] :
    True := trivial
