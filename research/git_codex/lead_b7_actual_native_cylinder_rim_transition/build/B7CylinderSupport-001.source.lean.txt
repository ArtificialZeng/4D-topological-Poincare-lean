import B7CylinderPatch

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.B7CylinderRim

open InteriorHalfSpace (E4)
open GlobalSelfPlumbing (Ambient)
open ThreeStageSmoothAtlas (blockSrc)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower physicalBoundary)
open Thm51Rows34.R2 (BlockPin)
open SmoothStageLead B7Thinning B7RetainedScale B7IdentityScale
open B7AngularRepair (Rooms)
open B7OuterCollar (CylinderCoords OuterRooms cylinderPoint)
open SSRimCharts (rimChart polar)
open DifferentialGeometry.Topology

variable {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q}
  {E : Extension Q k} (A : Band W k E)

def interiorWindow (τ d : ℝ) : Set (baseWindow A τ × unitInterval) :=
  (Subtype.val ⁻¹' ball (center k τ) d) ×ˢ (Subtype.val ⁻¹' Ioo (1-d) 1)

theorem interiorWindow_connected (τ d : ℝ) (hd : 0 < d) (hle : d ≤ windowSize A) :
    IsConnected (interiorWindow A τ d) := by
  let K := ball (center k τ) d
  let T := Ioo (1-d) (1 : ℝ)
  have hK : IsConnected K := (convex_ball _ _).isConnected ⟨_,mem_ball_self hd⟩
  have hT : IsConnected T := isConnected_Ioo (by linarith)
  have hsub : K ⊆ baseWindow A τ := fun _ hx => hx.trans_le hle
  have hs : d ≤ 1/8 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht : T ⊆ unitInterval := fun _ hx => ⟨by linarith [hx.1],hx.2.le⟩
  have hb : Subtype.val '' (Subtype.val ⁻¹' K : Set (baseWindow A τ)) = K :=
    image_preimage_eq_of_subset (by simpa only [Subtype.range_val] using hsub)
  have hc : Subtype.val '' (Subtype.val ⁻¹' T : Set unitInterval) = T :=
    image_preimage_eq_of_subset (by simpa only [Subtype.range_val] using ht)
  have hK' : IsConnected (Subtype.val ⁻¹' K : Set (baseWindow A τ)) := by
    refine ⟨⟨⟨center k τ,center_mem A τ⟩,mem_ball_self hd⟩,?_⟩
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [hb]
    exact hK.isPreconnected
  have hT' : IsConnected (Subtype.val ⁻¹' T : Set unitInterval) := by
    obtain ⟨s,hs⟩ := hT.nonempty
    refine ⟨⟨⟨s,ht hs⟩,hs⟩,?_⟩
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [hc]
    exact hT.isPreconnected
  exact hK'.prod hT' 

theorem free_end_physical (G : GeometricTower Q 3) (τ : ℝ) (b : baseWindow A τ) :
    nativePoint A G τ (b,1) ∈ physicalBoundary Q 3 := by
  change rootIn Q ((rootSpine G).cylinder
    (MappingCylinderHomotopy.freeEnd (rootSpine G).collapse (pointOf A τ b))) ∈ _
  rw [(rootSpine G).boundary_eq,pointOf_stage]
  have hq := (original_rim_source A τ b).1.1
  have hδ : delta Q k < ‖b.val.2‖ := by
    have hl := (baseWindow_bounds A b.property).2.1
    linarith [support_above_mark A,A.pos,hl]
  exact ((collar Q k).boundary _ hq).mpr (Or.inl ⟨Complex.ofReal_im _,hδ.le⟩)

/-- Both images of the connected strictly interior-time rectangle in
the accepted physical patch use the very same certified rim chart. -/
theorem admitted_positive_window (G : GeometricTower Q 3) (τ : ℝ) :
    rimChart (collar Q k) τ 0 ∈ (overlapAtlas Q).charts.atlas ∧
    ∃ (d c : ℝ) (hc : 0 < c) (hc' : c < 1),
      0 < d ∧ d ≤ windowSize A ∧
      IsConnected (nativePoint A G τ '' interiorWindow A τ d) ∧
      IsConnected (rootMap A hc hc' G '' (overlapBlock A G τ '' interiorWindow A τ d)) ∧
      ∀ (b : baseWindow A τ) (t : unitInterval), (b,t) ∈ interiorWindow A τ d →
        0 < t.val ∧ t.val < 1 ∧
        nativePoint A G τ (b,t) ∈ (rimChart (collar Q k) τ 0).source ∧
        nativePoint A G τ (b,constTime c hc.le hc'.le t) ∈ (rimChart (collar Q k) τ 0).source := by
  obtain ⟨d,c,hc,hc',hd,hle,_,hread⟩ := exists_shared_rim_support A G τ
  have hd' : d ≤ 1/8 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hconn := interiorWindow_connected A τ d hd hle
  refine ⟨rim_mem_overlapAtlas k τ 0,d,c,hc,hc',hd,hle,
    hconn.image _ (continuous_nativePoint A G τ).continuousOn,
    (hconn.image _ (continuous_overlapBlock A G τ).continuousOn).image _
      (rootMap A hc hc' G).continuous.continuousOn,?_⟩
  rintro b t ⟨hb,ht⟩
  have ht' : 1-d < t.val ∧ t.val < 1 := ht
  exact ⟨by linarith [ht'.1],ht'.2,hread b t hb ht'.1⟩

theorem raw_rim_read {x : Stage Q 3} {τ θ : ℝ}
    (hx : x ∈ (rimChart (collar Q k) τ θ).source) :
    ∃ q : Ambient, q ∈ SSRimCharts.rimSrc (collar Q k) τ θ ∧ (collar Q k).Γ q = x ∧
      (rimChart (collar Q k) τ θ x).val =
        !₂[(SSLeafPow.pow23 (SSRimCharts.forwardNormal (delta Q k) q)).re,q.1.re,
          (SSLeafPow.pow23 (SSRimCharts.forwardNormal (delta Q k) q)).im,argNear θ q.2] := by
  rw [SSRimCharts.rimChart_source] at hx
  obtain ⟨q,hq,rfl⟩ := hx
  exact ⟨q,hq,rfl,SSRimCharts.rimChart_apply_val (collar Q k) τ θ hq⟩

/-- The patched formula in the genuine rounded coordinates is smooth
on the specified common window once the literal outside read is
available there. No derivative of a base reparametrization is used. -/
theorem outside_patch_consumer (G : GeometricTower Q 3) (pin : BlockPin G)
    (τ α₀ d c : ℝ) (hc : 0 < c) (hc' : c < 1)
    (hwindow : ∀ (b : baseWindow A τ) (t : unitInterval), (b,t) ∈ interiorWindow A τ d →
      0 < t.val ∧
      nativePoint A G τ (b,t) ∈ (rimChart (collar Q k) τ 0).source ∧
      nativePoint A G τ (b,constTime c hc.le hc'.le t) ∈ (rimChart (collar Q k) τ 0).source)
    (hcarrier : ∀ (b : baseWindow A τ) (t : unitInterval), (b,t) ∈ interiorWindow A τ d →
      ∃ (o : FiniteKinkPorts.Outside (Kinks Q)) (α : ℝ),
        (pointOf A τ b).val = FiniteKinkPlumbing.outsideInclusion (RootSign Q) o ∧
        (o.2 : ℂ) = polar N α ∧ |α-α₀| < Real.pi ∧
        outsideForward ((α,(o.1 : ℂ)),t.val) ∈ blockSrc (none : CarrierLabel Q) ∧
        outsideForward (rescale c ((α,(o.1 : ℂ)),t.val)) ∈ blockSrc (none : CarrierLabel Q)) :
    let read := fun x : RootBlock Q => ((rimChart (collar Q k) τ 0) (rootIn Q x)).val
    let write := fun x : RootBlock Q => ((rimChart (collar Q k) τ 0) (rootMap A hc hc' G x)).val
    let U := overlapBlock A G τ '' interiorWindow A τ d
    let F := outsideRootFormula k τ α₀ c
    (∀ x ∈ U, F (read x) = write x ∧ Injective (fderiv ℝ F (read x))) ∧
      ContDiffOn ℝ ∞ F (read '' U) := by
  dsimp only
  have hl (b : baseWindow A τ) (t : unitInterval) (h : (b,t) ∈ interiorWindow A τ d) :
      let x := cylinderPoint G (pointOf A τ b) t
      let y := ((rimChart (collar Q k) τ 0) (rootIn Q x)).val
      let F := outsideRootFormula k τ α₀ c
      F y = ((rimChart (collar Q k) τ 0) (rootMap A hc hc' G x)).val ∧
        ContDiffAt ℝ ∞ F y ∧ Injective (fderiv ℝ F y) := by
    obtain ⟨ht,hx,hy⟩ := hwindow b t h
    obtain ⟨o,α,ho,hp,ha,hcar,hcar'⟩ := hcarrier b t h
    obtain ⟨_,_,_,_,_,_,he,hs,hr⟩ :=
      paired_outside_reads A G pin τ α₀ α b t o ho hp ha ht hc hc' hx hy hcar hcar'
    exact And.intro he (And.intro hs hr)
  constructor
  · rintro _ ⟨⟨b,t⟩,hm,rfl⟩
    exact ⟨(hl b t hm).1,(hl b t hm).2.2⟩
  · rintro _ ⟨_,⟨⟨b,t⟩,hm,rfl⟩,rfl⟩
    exact (hl b t hm).2.1.contDiffWithinAt

end Poincare4D.B7CylinderRim
