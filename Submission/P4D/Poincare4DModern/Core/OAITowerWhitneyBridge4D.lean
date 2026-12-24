import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16InterfaceV2_4D
import Submission.P4D.OAIBridge.PrescribedCollarTube

set_option maxSynthPendingDepth 3

noncomputable section


/-! Controlled passage from OAI towers to the full prescribed Whitney framing.
The remaining geometric data are separated tower neighborhoods and annular
adapters from inward parallel attaching circles to the fixed Whitney collars.
No disc embedding/filling is assumed in an adapter. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Topology Metric
open scoped Manifold ContDiff
open OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Normalize the two-dimensional Euclidean coordinates, preserving norms. -/
def oaiEuc2Iso : Euc2 ≃ₗᵢ[ℝ] ℂ :=
  ((stdOrthonormalBasis ℝ ℂ).reindex (finCongr Complex.finrank_real_complex)).repr.symm

/-- Unit base disk and normal disk of radius ρ in the OAI model. -/
def oaiThinParam (ρ : ℝ) (p : StandardHandle) : complexTwoSpace :=
  (oaiEuc2Iso p.1.1, ρ • oaiEuc2Iso p.2.1)

lemma oaiThinParam_mem {ρ : ℝ} (hρ : 0 < ρ) (p : StandardHandle) :
    oaiThinParam ρ p ∈ OAIBridge.closedNormalTube ρ := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
  · simpa [oaiThinParam] using norm_le_one_of_closedD2 p.1
  · simp only [oaiThinParam, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_left (norm_le_one_of_closedD2 p.2) hρ.le).trans_eq (mul_one ρ)

/-- The unrestricted coordinate version of the thin parametrization. -/
def oaiThinHomeo (ρ : ℝ) (hρ : 0 < ρ) : (Euc2 × Euc2) ≃ₜ complexTwoSpace :=
  oaiEuc2Iso.toHomeomorph.prodCongr
    (oaiEuc2Iso.toHomeomorph.trans (Homeomorph.smulOfNeZero ρ hρ.ne'))

lemma oaiThinHomeo_eq {ρ : ℝ} (hρ : 0 < ρ) (p : StandardHandle) :
    oaiThinHomeo ρ hρ (p.1.1, p.2.1) = oaiThinParam ρ p := rfl

lemma oaiThinParam_embedding {ρ : ℝ} (hρ : 0 < ρ) :
    IsEmbedding (oaiThinParam ρ) := by
  exact (oaiThinHomeo ρ hρ).isEmbedding.comp
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)

lemma oaiThinParam_openInterior {ρ : ℝ} (hρ : 0 < ρ) :
    IsOpen (oaiThinParam ρ '' handleInterior) := by
  let s : Set (Euc2 × Euc2) := OpenD2 ×ˢ OpenD2
  have heq : oaiThinParam ρ '' handleInterior = oaiThinHomeo ρ hρ '' s := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), hp, (oaiThinHomeo_eq hρ p)⟩
    · rintro ⟨⟨u,v⟩, hp, rfl⟩
      let p : StandardHandle := (⟨u, ball_subset_closedBall hp.1⟩,
        ⟨v, ball_subset_closedBall hp.2⟩)
      exact ⟨p, hp, (oaiThinHomeo_eq hρ p).symm⟩
  rw [heq]
  exact (oaiThinHomeo ρ hρ).isOpenMap _ (isOpen_ball.prod isOpen_ball)

/-- A chart containing an inward-parallel OAI tower and its attaching circle.
The inward domain U excludes the attaching circle, unlike the chart W. -/
structure OAIInwardTowerChart (M : Type) [TopologicalSpace M] where
  V : Set M
  W : Set complexTwoSpace
  U : Set complexTwoSpace
  chart : V ≃ₜ W
  openV : IsOpen V
  openW : IsOpen W
  openU : IsOpen U
  U_sub : U ⊆ W
  tower : Tower
  admissible : tower.Admissible
  levels : tower.HasLevels Tower.cappingPattern
  inward : InwardBoundary tower.attachingBoundary U
  interior_sub : tower.interiorSupport ⊆ U
  boundary_sub : MapsTo tower.attachingBoundary.chart attachingCircle W

namespace OAIInwardTowerChart

variable {M : Type} [TopologicalSpace M]

/-- Use OAI's own inward-neighborhood construction on a collared tower. -/
theorem exists_ofCollaredTower
    {V : Set M} {W : Set complexTwoSpace} (φ : V ≃ₜ W)
    (hv : IsOpen V) (hw : IsOpen W) (t : CollaredTower W)
    (hl : t.tower.HasLevels Tower.cappingPattern) :
    ∃ C : OAIInwardTowerChart M, C.V = V ∧ C.W = W ∧ C.tower = t.tower := by
  obtain ⟨U, hU, hu, hs, hi⟩ := t.exists_inward_neighborhood hw Subset.rfl
    (t.image.trans t.support_subset_ambient)
  exact ⟨⟨V,W,U,φ,hv,hw,hu,hU.trans sdiff_subset,t.tower,t.admissible,hl,hi,hs,
    fun p hp => t.support_subset_ambient (t.image (t.tower.inlet_subset
      (mem_image_of_mem _ hp)))⟩, rfl,rfl,rfl⟩

def lift (C : OAIInwardTowerChart M) (z : C.W) : M := C.chart.symm z

lemma lift_isOpenEmbedding (C : OAIInwardTowerChart M) : IsOpenEmbedding C.lift :=
  C.openV.isOpenEmbedding_subtypeVal.comp C.chart.symm.isOpenEmbedding

def inwardImage (C : OAIInwardTowerChart M) : Set M :=
  C.lift '' {z : C.W | z.1 ∈ C.U}

/-- Geometric thin-handle map supplied by an ambient OAI filling. -/
def thinMap (C : OAIInwardTowerChart M) {ρ : ℝ} (hρ : 0 < ρ)
    (d : complexTwoSpace ≃ₜ complexTwoSpace)
    (hd : MapsTo d (OAIBridge.closedNormalTube ρ) C.W) (p : StandardHandle) : M :=
  C.lift ⟨d (oaiThinParam ρ p), hd (oaiThinParam_mem hρ p)⟩

lemma thinMap_in_V (C : OAIInwardTowerChart M) {ρ : ℝ} (hρ : 0 < ρ)
    (d : complexTwoSpace ≃ₜ complexTwoSpace)
    (hd : MapsTo d (OAIBridge.closedNormalTube ρ) C.W) (p : StandardHandle) :
    C.thinMap hρ d hd p ∈ C.V := (C.chart.symm _).property

lemma thinMap_isEmbedding (C : OAIInwardTowerChart M) {ρ : ℝ} (hρ : 0 < ρ)
    (d : complexTwoSpace ≃ₜ complexTwoSpace)
    (hd : MapsTo d (OAIBridge.closedNormalTube ρ) C.W) :
    IsEmbedding (C.thinMap hρ d hd) := by
  apply C.lift_isOpenEmbedding.isEmbedding.comp
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  exact d.isEmbedding.comp (oaiThinParam_embedding hρ)

lemma thinMap_openInterior (C : OAIInwardTowerChart M) {ρ : ℝ} (hρ : 0 < ρ)
    (d : complexTwoSpace ≃ₜ complexTwoSpace)
    (hd : MapsTo d (OAIBridge.closedNormalTube ρ) C.W) :
    IsOpen (C.thinMap hρ d hd '' handleInterior) := by
  let s : Set C.W := Subtype.val ⁻¹' (d '' (oaiThinParam ρ '' handleInterior))
  have hs : IsOpen s := (d.isOpenMap _ (oaiThinParam_openInterior hρ)).preimage
    continuous_subtype_val
  have heq : C.thinMap hρ d hd '' handleInterior = C.lift '' s := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨_, hd (oaiThinParam_mem hρ p)⟩, ⟨_, ⟨p,hp,rfl⟩,rfl⟩, rfl⟩
    · rintro ⟨z, ⟨_, ⟨p,hp,rfl⟩, he⟩, rfl⟩
      refine ⟨p,hp,?_⟩
      exact congrArg C.lift (Subtype.ext he)
  rw [heq]
  exact C.lift_isOpenEmbedding.isOpenMap _ hs

/-- A point in the inward base disk, including the normal-fiber boundary,
lies in the transported inward domain. -/
lemma thinMap_in_inward (C : OAIInwardTowerChart M) {ρ : ℝ} (hρ : 0 < ρ)
    (d : complexTwoSpace ≃ₜ complexTwoSpace)
    (hd : MapsTo d (OAIBridge.closedNormalTube ρ) C.W)
    (hi : MapsTo d (OAIBridge.inwardNormalTube ρ) C.U)
    {p : StandardHandle} (hp : ‖(p.1 : Euc2)‖ < 1) :
    C.thinMap hρ d hd p ∈ C.inwardImage := by
  refine ⟨⟨_, hd (oaiThinParam_mem hρ p)⟩, hi ?_, rfl⟩
  exact ⟨mem_ball_zero_iff.mpr (by simpa [oaiThinParam] using hp),
    (oaiThinParam_mem hρ p).2⟩

end OAIInwardTowerChart

/-- The part of a reparametrized collar that survives as interior after gluing. -/
def oaiCollarOuterInterior : Set outerCollarAnnulus :=
  {p | (1/2 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧
    ‖(p.1.2 : Euc2)‖ < 1}

/-- The annular (not disk-filling) data for passing from an inward parallel
attaching circle to the prescribed thick seam. The new collar is required
at arbitrarily small normal radius. The inner half is expressed in the OAI
attaching chart, so it agrees with the filled handle by the boundary germ.
No reference to a filling homeomorphism occurs in these data. -/
structure OAIWhitneyAnnularAdapter {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) (A oldInner : Set M)
    (C : OAIInwardTowerChart M) (ρ : ℝ) where
  narrowBoundary : FramedDiskBoundary M K
  collar : OuterWhitneyCollar4D narrowBoundary b
  collar_sub : range collar.collarMap ⊆ A
  clear : Disjoint (collar.collarMap '' outerCollarOuterHalf) C.inwardImage
  boundary_eq : ∀ p : attachingRegion,
    ∃ h : C.tower.attachingBoundary.chart (oaiThinParam ρ p.1) ∈ C.W,
      narrowBoundary.map p = C.lift ⟨_,h⟩
  inner_eq : ∀ y ∈ collar.collarMap '' outerCollarInnerOpen,
    ∃ q ∈ handleInterior, 1 - ρ ≤ ‖(q.1 : Euc2)‖ ∧
      ∃ h : C.tower.attachingBoundary.chart (oaiThinParam ρ q) ∈ C.W,
        y = C.lift ⟨_,h⟩
  old_inner_sub : oldInner ⊆ collar.collarMap '' oaiCollarOuterInterior

/-- Geometry needed upstream of OAI filling, together with the annular
compatibility of the original framing. The chart lies inside A but its
attaching circle is inward of the old seam. A need not be open. -/
structure OAIWhitneyTowerModel {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) (A oldInner : Set M) where
  C : OAIInwardTowerChart M
  chart_sub : C.V ⊆ A
  radius : ℝ
  radius_pos : 0 < radius
  adapters : ∀ ρ : ℝ, 0 < ρ → ρ ≤ radius →
    (∀ p : complexTwoSpace, 1 - ρ ≤ ‖p.1‖ → ‖p.1‖ ≤ 1 →
      ‖p.2‖ ≤ ρ → C.tower.attachingBoundary.chart p ∈ C.W) →
    Nonempty (OAIWhitneyAnnularAdapter b A oldInner C ρ)

lemma gluedCollar_outerInterior_sub
    {M : Type} [MetricSpace M] {K K' : Set M}
    {b' : FramedDiskBoundary M K'} {b : FramedDiskBoundary M K}
    (D : FlatFramedDiskEmbedding b') (C : OuterWhitneyCollar4D b' b)
    (hOuter : Disjoint (C.collarMap '' outerCollarOuterHalf) (range D.map))
    (hInner : C.collarMap '' outerCollarInnerOpen ⊆ D.map '' handleInterior) :
    C.collarMap '' oaiCollarOuterInterior ⊆
      (D.glueOuterCollar C hOuter hInner).map '' handleInterior := by
  rintro y ⟨p, hp, rfl⟩
  refine ⟨p.1, ⟨mem_ball_zero_iff.mpr hp.2.1, mem_ball_zero_iff.mpr hp.2.2⟩, ?_⟩
  dsimp only [FlatFramedDiskEmbedding.glueOuterCollar]
  rw [dite_eq_right (not_le_of_gt hp.1)]

/-- Apply the machine-checked filling theorem, shrink normal fibers in the
OAI chart, and then glue the annular adapter. The full prescribed framing
and the entire old inner collar are retained. -/
theorem OAIWhitneyTowerModel.exists_flat_framed
    {M : Type} [MetricSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    {A oldInner : Set M} (T : OAIWhitneyTowerModel b A oldInner)
    (hAK : Disjoint A K) :
    ∃ F : FlatFramedDiskEmbedding b, range F.map ⊆ A ∧
      oldInner ⊆ F.map '' handleInterior := by
  let C := T.C
  obtain ⟨D⟩ := OAIBridge.exists_local_flat_disk_of_openEmbedding_tower
    C.chart C.tower C.openW C.admissible C.levels C.openU C.U_sub
    C.inward C.interior_sub C.boundary_sub
  obtain ⟨ρ,hρ,hρmax,hW,hU,hg⟩ := OAIBridge.exists_inward_framed_tube
    C.openU C.openW D.closedCore D.interior D.germ C.inward T.radius T.radius_pos
  have hband : ∀ p : complexTwoSpace, 1-ρ ≤ ‖p.1‖ → ‖p.1‖ ≤ 1 →
      ‖p.2‖ ≤ ρ → C.tower.attachingBoundary.chart p ∈ C.W := by
    intro p h₁ h₂ h₃
    rw [← hg p h₁ (by linarith) h₃]
    exact hW ⟨mem_closedBall_zero_iff.mpr h₂, mem_closedBall_zero_iff.mpr h₃⟩
  obtain ⟨E⟩ := T.adapters ρ hρ hρmax hband
  let f := C.thinMap hρ D.ambient hW
  have hf_sub : range f ⊆ A := by
    rintro _ ⟨p,rfl⟩
    exact T.chart_sub (C.thinMap_in_V hρ D.ambient hW p)
  have hf_eq (p : StandardHandle) (hp : 1-ρ ≤ ‖(p.1 : Euc2)‖)
      (hw : C.tower.attachingBoundary.chart (oaiThinParam ρ p) ∈ C.W) :
      f p = C.lift ⟨_,hw⟩ := by
    apply congrArg C.lift
    apply Subtype.ext
    apply hg
    · simpa [oaiThinParam] using hp
    · have h := norm_le_one_of_closedD2 p.1
      simp only [oaiThinParam, LinearIsometryEquiv.norm_map]
      linarith
    · exact mem_closedBall_zero_iff.mp (oaiThinParam_mem hρ p).2
  let F : FlatFramedDiskEmbedding E.narrowBoundary :=
    { map := f
      isEmbedding := C.thinMap_isEmbedding hρ D.ambient hW
      isOpen_interior := C.thinMap_openInterior hρ D.ambient hW
      agrees_boundary := by
        intro p
        obtain ⟨hw, he⟩ := E.boundary_eq p
        have hp : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        exact (hf_eq p.1 (by linarith) hw).trans he.symm
      disjoint_obstacle := hAK.mono_left hf_sub }
  have hInner : E.collar.collarMap '' outerCollarInnerOpen ⊆ F.map '' handleInterior := by
    intro y hy
    obtain ⟨q,hq,hb,hw,he⟩ := E.inner_eq y hy
    exact ⟨q,hq,(hf_eq q hb hw).trans he.symm⟩
  have hOuter : Disjoint (E.collar.collarMap '' outerCollarOuterHalf) (range F.map) := by
    rw [Set.disjoint_left]
    rintro y ⟨p,hp,rfl⟩ ⟨q,hq⟩
    have hq' : ‖(q.1 : Euc2)‖ ≤ 1 := norm_le_one_of_closedD2 q.1
    by_cases h : ‖(q.1 : Euc2)‖ < 1
    · exact Set.disjoint_left.mp E.clear ⟨p,hp,rfl⟩
        (hq ▸ C.thinMap_in_inward hρ D.ambient hW hU h)
    · have heq : ‖(q.1 : Euc2)‖ = 1 := le_antisymm hq' (le_of_not_gt h)
      let q' : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr heq⟩
      let seam : outerCollarAnnulus := ⟨(⟨(1/2 : ℝ) • q.1.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), heq]
        norm_num⟩, q.2), by
        change (1/4 : ℝ) ≤ ‖(1/2 : ℝ) • q.1.1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), heq]
        norm_num⟩
      have hs : E.collar.collarMap seam = E.narrowBoundary.map q' := E.collar.seam_eq q'
      have hident : p = seam := E.collar.isEmbedding.injective
        (hq.symm.trans ((F.agrees_boundary q').trans hs.symm))
      have hnorm : ‖(seam.1.1 : Euc2)‖ = 1/2 := by
        change ‖(1/2 : ℝ) • q.1.1‖ = 1/2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), heq]; norm_num
      change (1/2 : ℝ) < ‖(p.1.1 : Euc2)‖ at hp
      rw [hident, hnorm] at hp
      exact (lt_irrefl _) hp
  refine ⟨F.glueOuterCollar E.collar hOuter hInner, ?_, ?_⟩
  · exact (F.glueOuterCollar_range_subset E.collar hOuter hInner).trans
      (union_subset hf_sub E.collar_sub)
  · exact E.old_inner_sub.trans (gluedCollar_outerInterior_sub F E.collar hOuter hInner)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.OAIInwardTowerChart.exists_ofCollaredTower
#print axioms Poincare4DModern.Core.OAIWhitneyTowerModel.exists_flat_framed
