import OAI.DifferentialTopology.Handles.TorusDisks
import OAI.DifferentialTopology.Handles.CornerTori

/-! The second-layer problem in the common model coordinates of the
selected three-level tower.  We use the same-level resolution alternative:
the fourth stage includes its actual .first thimble caps. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology
open OAI.DifferentialTopology.Handles
open OAI

/-- The outgoing double-point loops of the selected three-level
family have specified framed germs. Their continuous fillings are
in the allowed open model region, not assumed to avoid the three
previous levels. A retained trivial root meridian is recorded on each
collar so that OAI's complement-lifting operation is applicable.
The output resolves crossings *within* the fourth level, and all
fourth-level interior supports, including thimble caps, avoid the
entire previous tower and its collars as well as one another.
The allowed region V is to be placed in the control-small exterior
by the common model chart; no enlargement outside V is permitted. -/
def P1CSecondLayerSeparated : Prop :=
  ∀ {I : Type} [Finite I] {V : Set complexTwoSpace}
    (G : TowerFamily I V),
    IsOpen V →
    G.PairwiseDisjoint →
    (∀ i, (G i).tower.HasLevels
      [.uncapped, .uncapped, .partiallyCapped]) →
    (∀ j, ∃ d, SpanningDisk V (G.terminalBoundary j).circle d) →
    (∀ i, ∃ x ∈ (G i).collar.interiorSupport,
      HasTrivialMeridian V G.support x) →
    ∃ z : G.Terminal → Tower,
      G.CompatibleExtensions z ∧
      (∀ j, (z j).HasLevels [.partiallyCapped])

end Poincare4DModern.Core
