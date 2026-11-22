import OneChunkSanity

/-! A test of the proposed inference from the set exchange equations to face
incidence. The model uses intrinsic certified product chunks in a real
five-dimensional cylinder. It tests the carrier equations, separately from the
canonical trace provenance of H1–H5. -/

noncomputable section
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H7S

open Section10Skeleton Section10H6
open Section10H6.Sanity (pt continuous_pt pt_eta)

private def middleTime : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private def middleSlice : Set (W (⊤ : Opens Sphere4)) := {w | w.val.2 = middleTime}

private theorem closure_away_from_middle :
    closure ((univ : Set (W (⊤ : Opens Sphere4))) \ middleSlice) = univ := by
  apply eq_univ_of_forall
  intro w
  let line (t : unitInterval) : W (⊤ : Opens Sphere4) := pt Sphere4 w.val.1 t
  have hline : Continuous line :=
    (continuous_pt Sphere4).comp (continuous_const.prodMk continuous_id)
  have hsubset :
      closure ({middleTime}ᶜ : Set unitInterval) ⊆
        line ⁻¹' closure ((univ : Set (W (⊤ : Opens Sphere4))) \ middleSlice) := by
    apply closure_minimal _ (isClosed_closure.preimage hline)
    intro t ht
    exact subset_closure ⟨mem_univ _, ht⟩
  have hdense : Dense ({middleTime}ᶜ : Set unitInterval) := dense_compl_singleton middleTime
  have hw := hsubset (hdense w.val.2)
  change line w.val.2 ∈ closure ((univ : Set (W (⊤ : Opens Sphere4))) \ middleSlice) at hw
  simpa only [line, pt_eta] using hw

/-- With first removal and second addition empty, the very same nonempty middle
slice is added on the left and removed on the right. The closure retains that slice
on the right. Both certified products contain a point on it that both face reads
miss. Thus the transfer identity and carrier equations alone do not give incidence. -/
def TransferEquationsCounterTarget : Prop :=
  ∃ (Z : RelTriad (⊤ : Opens Sphere4)) (transfer : Set (W (⊤ : Opens Sphere4)))
    (x : W (⊤ : Opens Sphere4)),
    Nonempty (TopCertificate Z) ∧ Nonempty (CancellingPresentation Z) ∧
    Nonempty (TriadProduct Z) ∧
    Z.carrier = exchangedCarrier Z.carrier ∅ transfer ∧
    Z.carrier = exchangedCarrier Z.carrier transfer ∅ ∧
    x ∈ transfer ∧ x ∈ Z.carrier ∩ Z.carrier ∧
    x ∉ Z.upper ∧ x ∉ Z.lower ∧ x ∉ Z.side ∧ ¬ FaceIncidence Z Z

theorem transferEquations_counterexample : TransferEquationsCounterTarget := by
  let Z := Sanity.triad Sphere4
  have hp : (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) ∈ Sphere4 := by
    simp [Sphere4]
  let x := pt Sphere4 ⟨_, hp⟩ middleTime
  have hxU : x ∉ Z.upper := by
    intro hx
    change middleTime = (1 : unitInterval) at hx
    have h := congrArg Subtype.val hx
    norm_num [middleTime] at h
  have hxL : x ∉ Z.lower := by
    intro hx
    change middleTime = (0 : unitInterval) at hx
    have h := congrArg Subtype.val hx
    norm_num [middleTime] at h
  have hxS : x ∉ Z.side := fun h => h
  have hxC : x ∈ Z.carrier ∩ Z.carrier := ⟨mem_univ _, mem_univ _⟩
  refine ⟨Z, middleSlice, x, ⟨Sanity.certificate Sphere4⟩, ⟨Sanity.presentation Sphere4⟩,
    ⟨Sanity.product Sphere4⟩, ?_, ?_, rfl, hxC, hxU, hxL, hxS, ?_⟩
  · change univ = exchangedCarrier univ ∅ middleSlice
    simp [exchangedCarrier]
  · change univ = exchangedCarrier univ middleSlice ∅
    simp [exchangedCarrier, closure_away_from_middle]
  · intro h
    rcases h hxC with (⟨hu, _⟩ | ⟨hl, _⟩) | ⟨hs, _⟩
    · exact hxU hu
    · exact hxL hl
    · exact hxS hs

end Poincare4D.H7S
