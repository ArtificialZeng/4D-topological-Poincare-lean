import HoleRayParamPlaced

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

theorem placed_image_liftedCompact (H : ℝ × ℝ → ℝ) (e : List Bool) (q : List Step) (st : Step) :
    (lift4 (placeMap q st) ∘ stripMap H) '' liftedCompact H (leftEndpoint e) (rightEndpoint e) =
      placedDisk (q ++ [st]) H ∪ closedHole e (q ++ [st]) := by
  rw [image_comp, image_liftedCompact, image_union, placed_modelHole, placedDisk, placeOf_concat]

/-- The actual last-step chart can be chosen wholly inside coreU. -/
theorem core_neighbourhood {P : List Bool → Set (List Step)} (hne : ∀ e, ([] : List Step) ∉ P e)
    {rho eps kap : List Bool → ℝ} {W0 : List Bool → List Step → ℝ}
    {H : List Bool → List Step → ℝ × ℝ → ℝ}
    (hrho : ∀ e, rho e < rightEndpoint e - leftEndpoint e) (hD : IsDiskFamily P rho eps kap W0 H)
    {e : List Bool} {p : List Step} (hp : p ∈ P e) :
    ∃ (q : List Step) (st : Step) (V : Set Strip), p = q ++ [st] ∧ IsOpen V ∧
      liftedCompact (H e p) (leftEndpoint e) (rightEndpoint e) ⊆ V ∧
      Topology.IsOpenEmbedding (V.domRestrict (lift4 (placeMap q st) ∘ stripMap (H e p))) ∧
      (placedDisk p (H e p) ∪ closedHole e p) ⊆ (lift4 (placeMap q st) ∘ stripMap (H e p)) '' V ∧
      (lift4 (placeMap q st) ∘ stripMap (H e p)) '' V ⊆ coreU := by
  have hpne : p ≠ [] := fun h => hne e (h ▸ hp)
  obtain ⟨q, st, rfl⟩ : ∃ q st, p = q ++ [st] := ⟨p.dropLast, p.getLast hpne, (List.dropLast_append_getLast hpne).symm⟩
  obtain ⟨V, hV, hKV, hemb, hcover⟩ := placed_neighbourhood_of_diskHeight (hD.2.1 e _ hp) q st
  let F := lift4 (placeMap q st) ∘ stripMap (H e (q ++ [st]))
  have hc : ContinuousOn F V := continuousOn_iff_continuous_domRestrict.mpr hemb.continuous
  let V' := V ∩ F ⁻¹' coreU
  have hV' : IsOpen V' := hc.isOpen_inter_preimage hV isOpen_coreU
  have hsub : V' ⊆ V := inter_subset_left
  have hKcore : ∀ x ∈ liftedCompact (H e (q ++ [st])) (leftEndpoint e) (rightEndpoint e), F x ∈ coreU := by
    intro x hx
    have hm : F x ∈ placedDisk (q ++ [st]) (H e (q ++ [st])) ∪ closedHole e (q ++ [st]) := by
      rw [← placed_image_liftedCompact]
      exact ⟨x, hx, rfl⟩
    exact hm.elim (fun hz => placedDisk_subset_coreU hne hrho hD hp hz)
      (fun hz => closedHole_subset_coreU e _ hz)
  have hKV' : liftedCompact (H e (q ++ [st])) (leftEndpoint e) (rightEndpoint e) ⊆ V' :=
    fun x hx => ⟨hKV hx, hKcore x hx⟩
  have hi : Topology.IsOpenEmbedding (V'.domRestrict F) :=
    hemb.comp (Topology.IsOpenEmbedding.inclusion hsub (hV'.preimage continuous_subtype_val))
  refine ⟨q, st, V', rfl, hV', hKV', hi, ?_, ?_⟩
  · rw [← placed_image_liftedCompact]
    exact image_mono hKV'
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2

end Poincare4D.IdealDesign.HoleParam
