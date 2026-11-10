import HoleChartTransport
import IdealHoleCone

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint closedGap)

theorem coreTube_nil_eq_closedTube (s : Bool) : coreTube s [] = spanClosedTube 2 := by
  let g : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) := (gaugeH s).trans twistH
  have hn : ∀ x : Real.Angle × ℂ, ‖(g x).2‖ = ‖x.2‖ := norm_twist_gauge s
  have hg : g '' stageT = stageT := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_univ _, mem_closedBall_zero_iff.mpr (by rw [hn]; exact mem_closedBall_zero_iff.mp hy.2)⟩
    · intro hx
      refine ⟨g.symm x, ⟨mem_univ _, mem_closedBall_zero_iff.mpr ?_⟩, g.apply_symm_apply x⟩
      have h := hn (g.symm x)
      rw [g.apply_symm_apply] at h
      rw [← h]
      exact mem_closedBall_zero_iff.mp hx.2
  change tubeChart '' (twistH '' (gaugeH s '' (pathMap [] '' stageT))) = tubeChart '' stageT
  have hp : pathMap [] '' stageT = stageT := by
    change id '' stageT = stageT
    exact image_id _
  rw [hp, ← image_comp twistH (gaugeH s)]
  change tubeChart '' (g '' stageT) = tubeChart '' stageT
  rw [hg]

theorem placed_modelHole (q : List Step) (st : Step) (e : List Bool) :
    lift4 (placeMap q st) '' modelHole (leftEndpoint e) (rightEndpoint e) = closedHole e (q ++ [st]) := by
  have hs : placeMap q st '' spanClosedTube 2 = pathMap (q ++ [st]) '' stageT := by
    rw [← coreTube_nil_eq_closedTube st.s]
    simpa using placeMap_coreTube q st []
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨hs ▸ ⟨(Y.1, Y.2.2), hY.1, rfl⟩, hY.2⟩
  · intro hX
    have hx : (X.1, X.2.2) ∈ placeMap q st '' spanClosedTube 2 := hs ▸ hX.1
    obtain ⟨y, hy, he⟩ := hx
    refine ⟨(y.1, X.2.1, y.2), ⟨hy, hX.2⟩, ?_⟩
    have he1 : (placeMap q st y).1 = X.1 := congrArg Prod.fst he
    have he2 : (placeMap q st y).2 = X.2.2 := congrArg Prod.snd he
    exact Prod.ext he1 (Prod.ext rfl he2)

theorem norm_spatial_model {H : ℝ × ℝ → ℝ} {a b : ℝ} {X : Ambient}
    (hX : X ∈ (heightLift H '' truncDisk 2) ∪ modelHole a b) : ‖X.2.2‖ ≤ 1 := by
  rcases hX with ⟨p, hp, rfl⟩ | hX
  · exact (norm_spanMap_snd_le (mem_spanDomain.mp (truncDisk_subset_spanDomain 2 hp)).1).trans (by norm_num)
  · obtain ⟨⟨u, w⟩, ⟨_, hw⟩, he⟩ := hX.1
    have hh := norm_tubeChart_le_seventeen_sixtyfourths (u := u) (mem_closedBall_zero_iff.mp hw)
    have hz := congrArg Prod.snd he
    rw [hz] at hh
    exact hh.trans (by norm_num)

theorem placed_neighbourhood_of_diskHeight {e : List Bool} {s : Bool}
    {R : List Bool → Set (List Step)} {eps kap W0 : ℝ} {H : ℝ × ℝ → ℝ}
    (hD : IsDiskHeight e s R eps kap W0 H) (q : List Step) (st : Step) :
    ∃ V : Set Strip, IsOpen V ∧ liftedCompact H (leftEndpoint e) (rightEndpoint e) ⊆ V ∧
      Topology.IsOpenEmbedding (V.domRestrict (lift4 (placeMap q st) ∘ stripMap H)) ∧
      (placedDisk (q ++ [st]) H ∪ closedHole e (q ++ [st])) ⊆
        (lift4 (placeMap q st) ∘ stripMap H) '' V := by
  obtain ⟨V, hV, hKV, hF, _, _⟩ := model_neighbourhood_of_diskHeight hD
  let E := levelProd (placeChart q st) (Homeomorph.refl ℝ)
  have hE : ∀ x ∈ liftedCompact H (leftEndpoint e) (rightEndpoint e), stripMap H x ∈ E.source := by
    intro x hx
    have hm : stripMap H x ∈ (heightLift H '' truncDisk 2) ∪ modelHole (leftEndpoint e) (rightEndpoint e) := by
      rw [← image_liftedCompact]
      exact ⟨x, hx, rfl⟩
    exact mem_placeChart_source (outer_unit_mem_openT st (norm_spatial_model hm))
  obtain ⟨V', hV', hKV', _, _, hemb⟩ := transport_neighbourhood (stripMap H) hV hKV hF E hE
  have hEf : (E : Ambient → Ambient) = lift4 (placeMap q st) := by
    funext x
    simp only [E, levelProd_apply, placeChart_apply, Homeomorph.refl_apply, lift4, placeMap, Function.comp_apply, id_eq]
  refine ⟨V', hV', hKV', ?_, ?_⟩
  · simpa only [hEf] using hemb
  · have him : lift4 (placeMap q st) '' ((heightLift H '' truncDisk 2) ∪ modelHole (leftEndpoint e) (rightEndpoint e)) =
        placedDisk (q ++ [st]) H ∪ closedHole e (q ++ [st]) := by
      rw [image_union, placed_modelHole, placedDisk, placeOf_concat]
    rw [← him, ← image_liftedCompact, ← image_comp]
    exact image_mono hKV'

end Poincare4D.IdealDesign.HoleParam
