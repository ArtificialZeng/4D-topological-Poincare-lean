import ARCEnd
noncomputable section
namespace ARC.Final
/-- Exact final Euclidean interface: completeness comes from finite dimension,
and nontriviality comes from the target's dimension hypothesis. -/
theorem embeddedArcTarget_holds (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : ARC.embeddedArcTarget E := by
  intro hdim
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  exact ARC.embeddedArcTarget_holds hdim
end ARC.Final
