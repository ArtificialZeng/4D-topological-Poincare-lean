import ReferencePairModel
open Set Topology
example {α β : Type} [TopologicalSpace α] [TopologicalSpace β] {f : α → β} {s t : Set α}
    (hs : IsClosed s) (ht : IsClosed t) (h1 : ContinuousOn f s) (h2 : ContinuousOn f t) : ContinuousOn f (s ∪ t) := by
  exact?
