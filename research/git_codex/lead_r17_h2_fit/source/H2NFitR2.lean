import H2KMarkRepairWitness

/-! Layout revision R2, supplier part.

The index-zero fit of the accepted layout is an opaque choice from a type
that omits the certificate `bottomExtra = none`.  The R2 supplier chooses
from an existence statement that carries this certificate.  The other
certificates the downstream geometry needs are already fields of
`SharpFittedPatches`: the three upper roles are single coordinate balls
(`yt_eq`, `qa_eq`, `qt_eq`), and at positive indices the two away balls are
separated by `lower_clear` and `yAway_extends`
(`joint_positive_away_clearance`, re-proved below for any fit).  The squeeze
scale is kept, so the accepted smooth track and raw motion are reused. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The R2 existence statement: the index-zero certificate and the
accepted squeeze scale, at every index. -/
theorem sharpFittedPatchesR2_at (O : AnchoredOutput seed) (i : ℕ) :
    ∃ D : SharpFittedPatches (canonicalWindows O) i,
      (i = 0 → D.bottomExtra = none) ∧ D.b = (designedFit O i).b := by
  cases i with
  | zero =>
    obtain ⟨D,h1,h2⟩ := zero_fit_admits_no_extra O
    exact ⟨D,fun _ => h1,h2⟩
  | succ n => exact ⟨designedFit O (n+1),fun h => absurd h (Nat.succ_ne_zero n),rfl⟩

/-- Layout revision R2: the certified fit. -/
def designedFitR2 (O : AnchoredOutput seed) (i : ℕ) : SharpFittedPatches (canonicalWindows O) i :=
  Classical.choose (sharpFittedPatchesR2_at O i)

theorem designedFitR2_zero_no_extra (O : AnchoredOutput seed) :
    (designedFitR2 O 0).bottomExtra = none :=
  (Classical.choose_spec (sharpFittedPatchesR2_at O 0)).1 rfl

theorem designedFitR2_b (O : AnchoredOutput seed) (i : ℕ) :
    (designedFitR2 O i).b = (designedFit O i).b :=
  (Classical.choose_spec (sharpFittedPatchesR2_at O i)).2

private theorem footprint_connected (A : H2L.CoordinateFootprint (P ⊕ U)) :
    IsConnected A.carrier := by
  let e := chartAt Euclidean4 A.centre
  have hc : IsConnected (Metric.closedBall (e A.centre) A.radius) :=
    ⟨⟨_,Metric.mem_closedBall_self A.positive.le⟩,(convex_closedBall _ _).isPreconnected⟩
  exact hc.image _ (e.symm.continuousOn.mono A.target)

/-- Positive-index clearance holds for EVERY fit of the type (no choice
property is used): the two away balls exist and are disjoint. -/
theorem fit_positive_away_clearance (O : AnchoredOutput seed) {i : ℕ}
    (D : SharpFittedPatches (canonicalWindows O) i)
    (h : 0 < (canonicalWindows O).first i) :
    ∃ E : H2L.CoordinateFootprint (P ⊕ U), D.bottomExtra = some E ∧
      Disjoint D.bottomResident.carrier E.carrier := by
  let w := canonicalWindows O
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

/-- The away base of the R2 fit is a disjoint union of coordinate balls at
every index: one ball at zero (certificate), two disjoint ones at positive
indices (fields). -/
theorem designedFitR2_away_balls (O : AnchoredOutput seed) (i : ℕ) :
    ((designedFitR2 O i).bottomExtra = none ∧ i = 0) ∨
    (∃ E : H2L.CoordinateFootprint (P ⊕ U), (designedFitR2 O i).bottomExtra = some E ∧
      Disjoint (designedFitR2 O i).bottomResident.carrier E.carrier) := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    exact Or.inl ⟨designedFitR2_zero_no_extra O,rfl⟩
  · exact Or.inr (fit_positive_away_clearance O _ (joint_first_pos_of_index_pos O h))

end Poincare4D.H2N
