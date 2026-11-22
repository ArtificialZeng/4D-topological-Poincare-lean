import H2KMarkFitZero

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem footprint_connected (A : H2L.CoordinateFootprint (P ⊕ U)) :
    IsConnected A.carrier := by
  let e := chartAt Euclidean4 A.centre
  have hc : IsConnected (Metric.closedBall (e A.centre) A.radius) :=
    ⟨⟨_,Metric.mem_closedBall_self A.positive.le⟩,(convex_closedBall _ _).isPreconnected⟩
  exact hc.image _ (e.symm.continuousOn.mono A.target)

/-- With a positive first cut both required regions are inhabited. The
two connected balls therefore lie in separate regions in the actual fit. -/
theorem joint_positive_away_clearance (O : AnchoredOutput seed) (i : ℕ)
    (h : 0 < (canonicalWindows O).first i) :
    ∃ E : H2L.CoordinateFootprint (P ⊕ U), (designedFit O i).bottomExtra = some E ∧
      Disjoint (designedFit O i).bottomResident.carrier E.carrier := by
  let w := canonicalWindows O
  let D := designedFit O i
  let A := D.bottomResident.carrier
  let E := D.bottomExtra.elim ∅ H2L.CoordinateFootprint.carrier
  let V := foot U ⁻¹' (interior (tail w (w.first i)) \ tail w (w.middle i))
  let Z := foot U ⁻¹' (tail w (w.first i))ᶜ
  have hD : D.yAway = A ∪ E := D.bottom_eq
  have hV : IsOpen V := (isOpen_interior.sdiff (O.ends.raw.closed _)).preimage (foot_continuous U)
  have hZ : IsOpen Z := (O.ends.raw.closed _).isOpen_compl.preimage (foot_continuous U)
  have hVZ : Disjoint V Z := disjoint_left.2 (fun _ hu hv => hv (interior_subset hu.1))
  have hc : D.yAway ⊆ V ∪ Z := D.lower_clear
  have hsV : ¬ D.yAway ⊆ V := by
    intro hf
    obtain ⟨p,hp,hp'⟩ := D.yAway_extends h
    have hh := hf hp
    exact hp' ⟨interior_subset hh.1,fun hn => hh.2 (interior_subset hn)⟩
  have hsZ : ¬ D.yAway ⊆ Z := by
    intro hf
    obtain ⟨p,hp,hp'⟩ := D.yAway_resident
    exact (hf (interior_subset hp)) hp'.1
  have hA : A ⊆ V ∨ A ⊆ Z := IsPreconnected.subset_or_subset hV hZ hVZ
    (show A ⊆ V ∪ Z from (hD.symm ▸ hc : A ∪ E ⊆ V ∪ Z) |> subset_union_left.trans)
    (footprint_connected D.bottomResident).isPreconnected
  cases he : D.bottomExtra with
  | none =>
    have hE : E = ∅ := by dsimp [E]; rw [he]; rfl
    have hDA : D.yAway = A := by rw [hD,hE,union_empty]
    exact hA.elim (fun ha => (hsV (hDA.symm ▸ ha)).elim) (fun ha => (hsZ (hDA.symm ▸ ha)).elim)
  | some C =>
    have hE : E = C.carrier := by dsimp [E]; rw [he]; rfl
    have hE' : C.carrier ⊆ V ∨ C.carrier ⊆ Z :=
      IsPreconnected.subset_or_subset hV hZ hVZ
        (by rw [← hE]; exact subset_union_right.trans (hD ▸ hc))
        (footprint_connected C).isPreconnected
    refine ⟨C,rfl,?_⟩
    rcases hA with ha | ha <;> rcases hE' with hb | hb
    · exact (hsV (by rw [hD,hE]; exact union_subset ha hb)).elim
    · exact hVZ.mono ha hb
    · exact hVZ.symm.mono ha hb
    · exact (hsZ (by rw [hD,hE]; exact union_subset ha hb)).elim

end Poincare4D.H2K
