import Submission.P4D.Port436
import Submission.P4D.ShrinkFormalDomain

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Genuine convex neighborhoods and representative domains containing the
WHOLE compact convex spatial set. No point-only ball shrinking is used. -/
noncomputable section
set_option autoImplicit false
open Set Topology Metric
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms

namespace LashofFormalDiskNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive actual thickening of the whole compact convex set supplies
a convex open neighborhood inside the prescribed original open set. -/
theorem exists_convex_neighborhood (K : Set E) (hK : IsCompact K)
    (hconv : Convex ℝ K) (U : TopologicalSpace.Opens E) (hKU : K ⊆ U) :
    ∃ V : TopologicalSpace.Opens E, K ⊆ V ∧ V ≤ U ∧ Convex ℝ (V : Set E) := by
  obtain ⟨δ,hδ,hs⟩ := hK.exists_thickening_subset_open U.isOpen hKU
  exact ⟨⟨Metric.thickening δ K,Metric.isOpen_thickening⟩,
    Metric.self_subset_thickening hδ K,hs,hconv.thickening δ⟩

/-- In a proper normed space, the WHOLE original closed unit disk stays in
the constructed convex open domain, together with its actual center. -/
theorem exists_unitDisk_neighborhood [ProperSpace E]
    (U : TopologicalSpace.Opens E) (hDU : Metric.closedBall (0:E) 1 ⊆ U) :
    ∃ V : TopologicalSpace.Opens E, Metric.closedBall (0:E) 1 ⊆ V ∧ V ≤ U ∧
      Convex ℝ (V : Set E) ∧ (0:E) ∈ V := by
  obtain ⟨V,hDV,hVU,hV⟩ := exists_convex_neighborhood (Metric.closedBall (0:E) 1)
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) U hDU
  exact ⟨V,hDV,hVU,hV,hDV (Metric.mem_closedBall_self (by norm_num))⟩

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] [ChartedSpace E Q]

/-- Every actual compact-convex spatial germ has a true convex representative
inside any prescribed neighborhood of its ENTIRE original spatial set. -/
theorem exists_convex_representative {K : Set E} (hK : IsCompact K)
    (hconv : Convex ℝ K) (F : FormalGerm (E := E) P E Q K)
    (U : TopologicalSpace.Opens E) (hKU : K ⊆ U) :
    ∃ R : FormalRepresentative (E := E) P E Q K,
      R.domain ≤ U ∧ Convex ℝ (R.domain : Set E) ∧ germ R = F := by
  obtain ⟨R,rfl⟩ := exists_representative F
  obtain ⟨V,hKV,hVU,hV⟩ := exists_convex_neighborhood K hK hconv (U ⊓ R.domain)
    (fun x hx => ⟨hKU hx,R.contains hx⟩)
  exact ⟨shrinkDomain R V hKV (hVU.trans inf_le_right),
    hVU.trans inf_le_left,hV,germ_shrinkDomain R V hKV (hVU.trans inf_le_right)⟩

/-- The actual disk-germ specialization retains the whole disk in the
representative's contains field and proves the center membership separately. -/
theorem exists_unitDisk_convex_representative [ProperSpace E]
    (F : FormalGerm (E := E) P E Q (Metric.closedBall (0:E) 1))
    (U : TopologicalSpace.Opens E) (hDU : Metric.closedBall (0:E) 1 ⊆ U) :
    ∃ R : FormalRepresentative (E := E) P E Q (Metric.closedBall (0:E) 1),
      R.domain ≤ U ∧ Convex ℝ (R.domain : Set E) ∧ (0:E) ∈ R.domain ∧ germ R = F := by
  obtain ⟨R,hRU,hR,hRF⟩ := exists_convex_representative
    (isCompact_closedBall (0:E) 1) (convex_closedBall 0 1) F U hDU
  exact ⟨R,hRU,hR,R.contains (Metric.mem_closedBall_self (by norm_num)),hRF⟩

/-- The original agreement witness can be chosen on one convex open domain
containing ALL of K, with a true open source around its WHOLE section. -/
theorem exists_convex_agreement {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {F G : FormalRepresentative (E := E) P E Q K} (h : UniformlyAgree F G) :
    ∃ (V : TopologicalSpace.Opens E) (_hKV : K ⊆ V)
      (hVF : V ≤ F.domain) (hVG : V ≤ G.domain)
      (S : Set (FamilyTotal (E := E) P E V)),
      Convex ℝ (V : Set E) ∧ IsOpen S ∧
      (∀ b : P × V, (FamilyBundle (E := E) P E V).sectionMap b ∈ S) ∧
      ∀ z ∈ S,
        totalInclusion (E := E) hVF z ∈ F.map.source ∧
        totalInclusion (E := E) hVG z ∈ G.map.source ∧
        F.map.toFun (totalInclusion (E := E) hVF z) =
          G.map.toFun (totalInclusion (E := E) hVG z) := by
  obtain ⟨W,hKW,hWF,hWG,T,hT,ht,he⟩ := h
  obtain ⟨V,hKV,hVW,hV⟩ := exists_convex_neighborhood K hK hconv W hKW
  let J := totalInclusion (E := E) (P := P) hVW
  refine ⟨V,hKV,hVW.trans hWF,hVW.trans hWG,J ⁻¹' T,hV,
    hT.preimage J.continuous,?_,?_⟩
  · intro b
    change totalInclusion (E := E) hVW _ ∈ T
    rw [totalInclusion_section]
    exact ht _
  · intro z hz
    have hv := he (J z) hz
    simpa only [J,totalInclusion_comp] using hv

#print axioms exists_convex_neighborhood
#print axioms exists_unitDisk_neighborhood
#print axioms exists_convex_representative
#print axioms exists_unitDisk_convex_representative
#print axioms exists_convex_agreement

end LashofFormalDiskNeighborhood
