import HoleBodyCompact
import IdealDiskHoles

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology Filter
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.DigitPieceHeights (OnSide)
open DS045CantorGapIntervals (closedGap)

/-- Minimal model-level intersection input needed to glue the two parametrizations. -/
def MeetsOnlyEdge (H : ℝ × ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ p ∈ truncDisk 2, ∀ x : TubeDomain, ∀ h ∈ Icc a b, ‖x.val.2‖ ≤ 2 →
    heightLift H p = ((tubeChart x).1, h, (tubeChart x).2) →
      ∃ u : Real.Angle, p = innerCircleMap 2 u

/-- This intersection input follows from the original disk-height hypotheses. -/
theorem meetsOnlyEdge_of_diskHeight {e : List Bool} {s : Bool}
    {R : List Bool → Set (List Step)} {eps kap W : ℝ} {H : ℝ × ℝ → ℝ}
    (hH : IsDiskHeight e s R eps kap W H) :
    MeetsOnlyEdge H (DS045CantorGapIntervals.leftEndpoint e) (DS045CantorGapIntervals.rightEndpoint e) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsides, -⟩ := hH
  intro p hp x h hh hx he
  have hsp : spanMap p = tubeChart x :=
    Prod.ext (congrArg (fun z : Ambient => z.1) he) (congrArg (fun z : Ambient => z.2.2) he)
  have hht : H p = h := congrArg (fun z : Ambient => z.2.1) he
  have hpre : p ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := by
    refine ⟨hp, ?_⟩
    change spanMap p ∈ spanClosedTube 2
    rw [hsp]
    exact ⟨x.val, ⟨mem_univ _, mem_closedBall_zero_iff.mpr hx⟩, rfl⟩
  rw [truncDisk_inter_preimage (by norm_num) le_rfl] at hpre
  rcases hpre with (hpE | hpA) | hpB
  · have hE : truncEdge 2 = range (innerCircleMap 2) := by
      rw [truncEdge_eq (by norm_num : (0 : ℝ) < 2) le_rfl, range_innerCircleMap]
    rw [hE] at hpE
    obtain ⟨u, hu⟩ := hpE
    exact ⟨u, hu.symm⟩
  · obtain ⟨z, hz, hpz⟩ := hpA
    change hatchHomeo false z = p at hpz
    have hd := not_mem_closedGap_of_onSide (hsides false z (mem_closedBall_zero_iff.mp hz))
    exact False.elim (hd (by rw [hpz, hht]; exact hh))
  · obtain ⟨z, hz, hpz⟩ := hpB
    change hatchHomeo true z = p at hpz
    have hd := not_mem_closedGap_of_onSide (hsides true z (mem_closedBall_zero_iff.mp hz))
    exact False.elim (hd (by rw [hpz, hht]; exact hh))

def liftedCompact (H : ℝ × ℝ → ℝ) (a b : ℝ) : Set Strip :=
  diskLift '' truncDisk 2 ∪ Set.range (bodyLift H : BodyParams a b → Strip)

theorem compact_liftedCompact {H : ℝ × ℝ → ℝ} (hH : Continuous H) (a b : ℝ) :
    IsCompact (liftedCompact H a b) :=
  ((isCompact_truncDisk (by norm_num : (0 : ℝ) ≤ 2) le_rfl).image continuous_diskLift).union
    (compact_bodyLift hH a b)

theorem stripMap_injOn_liftedCompact {H : ℝ × ℝ → ℝ} {a b : ℝ}
    (hi : InjOn (heightLift H) (truncDisk 2)) (hE : MeetsOnlyEdge H a b) :
    InjOn (stripMap H) (liftedCompact H a b) := by
  have ht := stripMap_injOn_tubeStrip H
  have hb : range (bodyLift H : BodyParams a b → Strip) ⊆
      range (fun p : TubeDomain × ℝ => tubeStrip H p.1 p.2) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(bodyTube p, p.2.2.val), rfl⟩
  have hd : InjOn (stripMap H) (diskLift '' truncDisk 2) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    rw [stripMap_diskLift, stripMap_diskLift] at he
    rw [hi hp hq he]
  have hm : ∀ p ∈ truncDisk 2, ∀ q : BodyParams a b,
      stripMap H (diskLift p) = stripMap H (bodyLift H q) → diskLift p = bodyLift H q := by
    intro p hp q he
    rw [stripMap_diskLift, bodyLift, stripMap_tubeStrip] at he
    obtain ⟨u, hu⟩ := hE p hp (bodyTube q) q.2.2.val q.2.2.property
      (mem_closedBall_zero_iff.mp q.2.1.property) he
    have hx : diskLift p ∈ range (fun p : TubeDomain × ℝ => tubeStrip H p.1 p.2) := by
      rw [hu]
      exact ⟨(edgeSource u, H (innerCircleMap 2 u)), tubeStrip_edge H u⟩
    apply ht hx (hb ⟨q, rfl⟩)
    rw [stripMap_diskLift, bodyLift, stripMap_tubeStrip]
    exact he
  rintro x (hx | hx) y (hy | hy) he
  · exact hd hx hy he
  · obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact hm p hp q he
  · obtain ⟨q, rfl⟩ := hx
    obtain ⟨p, hp, rfl⟩ := hy
    exact (hm p hp q he.symm).symm
  · exact ht (hb hx) (hb hy) he

/-- Model-level M2 chart: one open strip chart contains the entire disk and the
closed tube box; its two descriptions agree on their common edge. -/
theorem exists_model_neighbourhood {H : ℝ × ℝ → ℝ} {a b : ℝ} (hH : Continuous H)
    (hi : InjOn (heightLift H) (truncDisk 2)) (hE : MeetsOnlyEdge H a b) :
    ∃ V : Set Strip, IsOpen V ∧ liftedCompact H a b ⊆ V ∧
      Topology.IsOpenEmbedding (V.domRestrict (stripMap H)) ∧ IsOpen (stripMap H '' V) :=
  exists_strip_neighbourhood hH (compact_liftedCompact hH a b) (stripMap_injOn_liftedCompact hi hE)

/-- The October closed hole, before the last-step placement. -/
def modelHole (a b : ℝ) : Set Ambient :=
  {X | (X.1, X.2.2) ∈ spanClosedTube 2 ∧ X.2.1 ∈ Icc a b}

theorem image_liftedCompact (H : ℝ × ℝ → ℝ) (a b : ℝ) :
    stripMap H '' liftedCompact H a b = (heightLift H '' truncDisk 2) ∪ modelHole a b := by
  ext X
  constructor
  · rintro ⟨v, (hv | hv), rfl⟩
    · obtain ⟨p, hp, rfl⟩ := hv
      exact Or.inl ⟨p, hp, (stripMap_diskLift H p).symm⟩
    · obtain ⟨p, rfl⟩ := hv
      right
      rw [bodyLift, stripMap_tubeStrip]
      exact ⟨⟨(p.1, p.2.1.val), ⟨mem_univ _, p.2.1.property⟩, rfl⟩, p.2.2.property⟩
  · rintro (⟨p, hp, rfl⟩ | hX)
    · exact ⟨diskLift p, Or.inl ⟨p, hp, rfl⟩, stripMap_diskLift H p⟩
    · obtain ⟨⟨u, w⟩, ⟨_, hw⟩, he⟩ := hX.1
      let p : BodyParams a b := (u, ⟨w, hw⟩, ⟨X.2.1, hX.2⟩)
      refine ⟨bodyLift H p, Or.inr ⟨p, rfl⟩, ?_⟩
      rw [bodyLift, stripMap_tubeStrip]
      have hf : (tubeChart (bodyTube p)).1 = X.1 := congrArg Prod.fst he
      have hs : (tubeChart (bodyTube p)).2 = X.2.2 := congrArg Prod.snd he
      exact Prod.ext hf (Prod.ext rfl hs)

/-- Model M2 with every hypothesis discharged by IsDiskHeight. The open image
contains the whole hole and disk, and the map retains the exact tube coordinates. -/
theorem model_neighbourhood_of_diskHeight {e : List Bool} {s : Bool}
    {R : List Bool → Set (List Step)} {eps kap W : ℝ} {H : ℝ × ℝ → ℝ}
    (hD : IsDiskHeight e s R eps kap W H) :
    ∃ V : Set Strip, IsOpen V ∧
      liftedCompact H (DS045CantorGapIntervals.leftEndpoint e) (DS045CantorGapIntervals.rightEndpoint e) ⊆ V ∧
      Topology.IsOpenEmbedding (V.domRestrict (stripMap H)) ∧ IsOpen (stripMap H '' V) ∧
      ((heightLift H '' truncDisk 2) ∪
        modelHole (DS045CantorGapIntervals.leftEndpoint e) (DS045CantorGapIntervals.rightEndpoint e)) ⊆
          stripMap H '' V := by
  have hE := meetsOnlyEdge_of_diskHeight hD
  obtain ⟨-, -, -, -, hH, -, -, -, -, hi, -⟩ := hD
  obtain ⟨V, hV, hKV, hemb, him⟩ := exists_model_neighbourhood hH
    (hi.mono (truncDisk_subset_spanDomain 2)) hE
  exact ⟨V, hV, hKV, hemb, him, by rw [← image_liftedCompact]; exact Set.image_mono hKV⟩


end Poincare4D.IdealDesign.HoleParam
