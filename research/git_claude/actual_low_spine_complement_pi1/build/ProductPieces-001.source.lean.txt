import ProductLoopDead
import SourceMeridian

/-! Product chart pieces at every core point of an original finite-kink block.

Every canonical chart ball is a product `B₁ ×ˢ B₂` (sup norm). The core inside it is `{z ∈ Z₁} ∪ {w ∈ Z₂}`, with
`Zᵢ ⊆ {0}`. Every normal slice of the piece is a family of normal circles of the actual joint pushoff `jointPush`
at a non-centre source point, possibly precomposed with a norm-preserving linear twist. The literal formulas:
* outside chart: `outsideChart p = jointPush (p.1, p.2)`;
* seam chart `a`: `finiteSeamMap a q = jointPush (center a + q.1, q.2)`, on both the low and the high piece;
* local chart `k`:
  - sheet `{w = 0}`: `localChart k p = jointPush (center (k,false) + p.1, p.2)`;
  - sheet `{z = 0}`: `localChart k p = jointPush (center (k,true) + twist p.2, twist p.1)`;
* outer band: `outsideInclusion (z, w) = jointPush (z, w)`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function Metric
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkCore (SourceDisk sourceCenter)
open FiniteNormalPushOff (jointPush)
open DifferentialGeometry.Topology

variable {n : ℕ}

/-- A product chart piece of a finite-kink block, with joint-pushoff normal slices. -/
structure ProductPiece (sign : Fin n → Bool) where
  B₁ : Set Plane
  B₂ : Set Plane
  Z₁ : Set Plane
  Z₂ : Set Plane
  convex₁ : Convex ℝ B₁
  convex₂ : Convex ℝ B₂
  hZ₁ : Z₁ ⊆ {0}
  hZ₂ : Z₂ ⊆ {0}
  Φ : ↥(B₁ ×ˢ B₂) → FiniteKinkPlumbing.Space sign
  emb : IsOpenEmbedding Φ
  core : ∀ k : ↥(B₁ ×ˢ B₂), Φ k ∈ FiniteKinkRetraction.coreSet sign ↔ (k : Ambient).1 ∈ Z₁ ∨ (k : Ambient).2 ∈ Z₂
  conn₁ : IsPathConnected (B₁ \ Z₁)
  conn₂ : IsPathConnected (B₂ \ Z₂)
  dense₁ : ∀ z ∈ B₁, ∀ r > 0, ∃ z' ∈ B₁ \ Z₁, dist z' z < r
  dense₂ : ∀ w ∈ B₂, ∀ r > 0, ∃ w' ∈ B₂ \ Z₂, dist w' w < r
  slice₂ : (0 : Plane) ∈ Z₂ → ∃ ρ, 0 < ρ ∧ ρ ≤ normalRadius ∧ B₂ = ball 0 ρ ∧ ∀ z ∈ B₁, z ∉ Z₁ →
    ∃ (y : SourceDisk n) (φ : Plane ≃L[ℝ] Plane), (∀ a, y ≠ sourceCenter a) ∧ (∀ w, ‖φ w‖ = ‖w‖) ∧
      ∀ (w : Plane) (hw : (z, w) ∈ B₁ ×ˢ B₂) (ν : GlobalPlumbingPushOff.NormalDisk), (ν : Plane) = φ w →
        Φ ⟨(z, w), hw⟩ = jointPush sign (y, ν)
  slice₁ : (0 : Plane) ∈ Z₁ → ∃ ρ, 0 < ρ ∧ ρ ≤ normalRadius ∧ B₁ = ball 0 ρ ∧ ∀ w ∈ B₂, w ∉ Z₂ →
    ∃ (y : SourceDisk n) (φ : Plane ≃L[ℝ] Plane), (∀ a, y ≠ sourceCenter a) ∧ (∀ z, ‖φ z‖ = ‖z‖) ∧
      ∀ (z : Plane) (hz : (z, w) ∈ B₁ ×ˢ B₂) (ν : GlobalPlumbingPushOff.NormalDisk), (ν : Plane) = φ z →
        Φ ⟨(z, w), hz⟩ = jointPush sign (y, ν)
  PB : Disjoint (range Φ) (ActualReembeddingContract.positiveBoundary sign)
  neg : ∀ a, FiniteCorrectedOuterMark.correctedMark sign a ∈ range Φ → ‖(a.2 : Plane)‖ < normalRadius

/-! ## Helpers -/

theorem prod_diff_core (B₁ B₂ Z₁ Z₂ : Set Plane) :
    (B₁ ×ˢ B₂) \ {q : Ambient | q.1 ∈ Z₁ ∨ q.2 ∈ Z₂} = (B₁ \ Z₁) ×ˢ (B₂ \ Z₂) := by
  ext q
  simp only [mem_sdiff, mem_prod, mem_ofPred_eq, not_or]
  tauto

/-- The underlying flat piece. -/
def ProductPiece.toFlat {sign : Fin n → Bool} (F : ProductPiece sign) :
    FlatPiece (FiniteKinkRetraction.coreSet sign) Ambient where
  K := F.B₁ ×ˢ F.B₂
  convex := F.convex₁.prod F.convex₂
  P := {q : Ambient | q.1 ∈ F.Z₁ ∨ q.2 ∈ F.Z₂}
  Φ := F.Φ
  emb := F.emb
  core := F.core
  conn := by rw [prod_diff_core]; exact F.conn₁.prod F.conn₂
  dense := by
    intro y hy r hr
    obtain ⟨z, hz, hzd⟩ := F.dense₁ y.1 hy.1 r hr
    obtain ⟨w, hw, hwd⟩ := F.dense₂ y.2 hy.2 r hr
    refine ⟨(z, w), ⟨hz.1, hw.1⟩, fun h => h.elim hz.2 hw.2, ?_⟩
    rw [Prod.dist_eq]
    exact max_lt hzd hwd

theorem zero_set_cases {Z : Set Plane} (hZ : Z ⊆ {0}) : Z = ∅ ∨ Z = {0} :=
  Set.subset_singleton_iff_eq.mp hZ

theorem dense_ball_diff (c : Plane) (ρ : ℝ) {Z : Set Plane} (hZ : Z ⊆ {0}) :
    ∀ z ∈ ball c ρ, ∀ r > 0, ∃ z' ∈ ball c ρ \ Z, dist z' z < r := by
  intro z hz r hr
  by_cases h0 : z = 0
  · subst h0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_ball (0 : Plane) hz
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min ε r / 2 := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδdef]; positivity
    have hδε : δ < ε := by rw [hδdef]; linarith [min_le_left ε r]
    have hδr : δ < r := by rw [hδdef]; linarith [min_le_right ε r]
    have hd : dist (δ : Plane) 0 = δ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    refine ⟨(δ : Plane), ⟨hball (by rw [mem_ball, hd]; exact hδε), fun h => ?_⟩, by rw [hd]; exact hδr⟩
    have := hZ h
    rw [mem_singleton_iff, Complex.ofReal_eq_zero] at this
    exact hδ.ne' this
  · exact ⟨z, ⟨hz, fun h => h0 (hZ h)⟩, by rw [dist_self]; exact hr⟩

theorem dense_convex_diff_empty (B : Set Plane) : ∀ z ∈ B, ∀ r > 0, ∃ z' ∈ B \ (∅ : Set Plane), dist z' z < r :=
  fun z hz r hr => ⟨z, ⟨hz, fun h => h⟩, by rw [dist_self]; exact hr⟩

theorem conn_ball_diff (c : Plane) {ρ : ℝ} (hρ : 0 < ρ) {Z : Set Plane} (hZ : Z ⊆ {0})
    (hc : (0 : Plane) ∈ Z → c = 0) : IsPathConnected (ball c ρ \ Z) := by
  rcases zero_set_cases hZ with rfl | rfl
  · rw [sdiff_empty]
    exact (convex_ball c ρ).isPathConnected ⟨c, mem_ball_self hρ⟩
  · rw [hc (mem_singleton 0)]
    exact isPathConnected_ball_diff_zero 0 hρ (Or.inl rfl)

/-! ## Source points and the joint pushoff -/

theorem width_eq : GlobalPlumbingSeam.width = 1 / 32 := rfl

/-- A source point near the hole centre `a`. -/
def holeSource (a : FiniteKinkPorts.Label n) (z : Plane) (hz : ‖z‖ ≤ portRadius + GlobalPlumbingSeam.width) :
    SourceDisk n :=
  ⟨FiniteKinkPorts.center a + z, mem_closedBall_zero_iff.mpr (by
    have h1 := FiniteKinkPorts.norm_center_le a
    have h2 := norm_add_le (FiniteKinkPorts.center a) z
    rw [width_eq] at hz
    dsimp [FiniteKinkPorts.outerRadius]
    norm_num at hz
    linarith)⟩

theorem holeSource_ne (a : FiniteKinkPorts.Label n) (z : Plane) (hz : ‖z‖ ≤ portRadius + GlobalPlumbingSeam.width)
    (hz0 : z ≠ 0) (b : FiniteKinkPorts.Label n) : holeSource a z hz ≠ sourceCenter b := by
  intro h
  have hv : FiniteKinkPorts.center a + z = FiniteKinkPorts.center b := congrArg Subtype.val h
  by_cases hab : a = b
  · subst hab
    exact hz0 (by simpa using hv)
  · have hsep := FiniteKinkPorts.center_separation a b hab
    rw [← hv, dist_self_add_right] at hsep
    rw [width_eq] at hz
    norm_num at hz
    linarith

theorem holeSource_mem (a : FiniteKinkPorts.Label n) (z : Plane) (hz : ‖z‖ ≤ portRadius + GlobalPlumbingSeam.width)
    (hzR : ‖z‖ ≤ portRadius) : holeSource a z hz ∈ FiniteKinkCore.holePiece a := by
  change dist (FiniteKinkPorts.center a + z) (FiniteKinkPorts.center a) ≤ portRadius
  rw [dist_self_add_left]
  exact hzR

theorem jointPush_hole (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (z : Plane)
    (hz : ‖z‖ ≤ portRadius + GlobalPlumbingSeam.width) (hzR : ‖z‖ ≤ portRadius) (w : GlobalPlumbingPushOff.NormalDisk) :
    jointPush sign (holeSource a z hz, w) = FiniteKinkPlumbing.localInclusion sign a.1
      (GlobalPlumbingPushOff.localSheet (sign a.1) a.2 ⟨z, mem_closedBall_zero_iff.mpr hzR⟩ w) := by
  have h := FiniteNormalPushOff.jointPush_on_piece sign (some a) ⟨(holeSource a z hz, w), holeSource_mem a z hz hzR⟩
  refine h.trans ?_
  change FiniteKinkPlumbing.localInclusion sign a.1
    (GlobalPlumbingPushOff.localSheet (sign a.1) a.2 (FiniteKinkCore.holeCoordinate a ⟨_, _⟩) w) = _
  congr 2
  apply Subtype.ext
  change FiniteKinkPorts.center a + z - FiniteKinkPorts.center a = z
  abel

theorem jointPush_outer (sign : Fin n → Bool) (x : SourceDisk n) (hx : (x : Plane) ∈ FiniteKinkPorts.outsideBase n)
    (w : GlobalPlumbingPushOff.NormalDisk) :
    jointPush sign (x, w) = FiniteKinkPlumbing.outsideInclusion sign (⟨x, hx⟩, w) :=
  FiniteNormalPushOff.jointPush_on_piece sign none ⟨(x, w), hx⟩

theorem ne_center_of_mem_outsideBase {x : SourceDisk n} (hx : (x : Plane) ∈ FiniteKinkPorts.outsideBase n)
    (a : FiniteKinkPorts.Label n) : x ≠ sourceCenter a := by
  intro h
  apply hx.2
  refine mem_iUnion.mpr ⟨a, ?_⟩
  rw [mem_ball, show (x : Plane) = FiniteKinkPorts.center a from congrArg Subtype.val h, dist_self]
  norm_num [GlobalSelfPlumbing.portRadius]

/-! ## The canonical charts are joint pushoff charts -/

theorem outsideChart_eq (sign : Fin n → Bool) (p : FiniteNormalGerms.outsideSource n) (x : SourceDisk n)
    (hx : (x : Plane) = (p : Ambient).1) (w : GlobalPlumbingPushOff.NormalDisk) (hw : (w : Plane) = (p : Ambient).2) :
    FiniteNormalGerms.outsideChart sign p = jointPush sign (x, w) := by
  have hb : (x : Plane) ∈ FiniteKinkPorts.outsideBase n := hx ▸ FiniteKinkAtlas.freeBase_subset n p.2.1
  rw [jointPush_outer sign x hb w]
  change FiniteKinkPlumbing.outsideInclusion sign (FiniteNormalGerms.outsideLift p) = _
  congr 1
  exact Prod.ext (Subtype.ext hx.symm) (Subtype.ext hw.symm)

theorem localSource_fst_lt (p : GlobalPlumbingInteriorCharts.localSource) : ‖(p : Ambient).1‖ < portRadius := by
  rcases p.2 with h | h
  · exact h.1
  · exact h.1.trans (by norm_num [GlobalSelfPlumbing.normalRadius, GlobalSelfPlumbing.portRadius])

theorem localSource_snd_lt (p : GlobalPlumbingInteriorCharts.localSource) : ‖(p : Ambient).2‖ < portRadius := by
  rcases p.2 with h | h
  · exact h.2.trans (by norm_num [GlobalSelfPlumbing.normalRadius, GlobalSelfPlumbing.portRadius])
  · exact h.2

theorem localLift_eq (negative : Bool) (p : GlobalPlumbingInteriorCharts.localSource)
    (q : GlobalSelfPlumbing.LocalPatch negative)
    (hq : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q = p) :
    GlobalPlumbingInteriorCharts.localLift negative p = q := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  change ((KinkyPlumbing.closedPlumbingHomeomorph negative _ ((KinkyPlumbing.closedPlumbingHomeomorph negative _).symm
    _)) : Ambient) = _
  rw [Homeomorph.apply_symm_apply]
  exact hq.symm

theorem localChart_eq_sheet₁ (sign : Fin n → Bool) (k : Fin n) (p : GlobalPlumbingInteriorCharts.localSource)
    (x : SourceDisk n) (hx : (x : Plane) = FiniteKinkPorts.center (k, false) + (p : Ambient).1)
    (w : GlobalPlumbingPushOff.NormalDisk) (hw : (w : Plane) = (p : Ambient).2) :
    FiniteNormalGerms.localChart sign k p = jointPush sign (x, w) := by
  have hR : ‖(p : Ambient).1‖ ≤ portRadius := (localSource_fst_lt p).le
  have hz : ‖(p : Ambient).1‖ ≤ portRadius + GlobalPlumbingSeam.width :=
    hR.trans (le_add_of_nonneg_right (by rw [width_eq]; norm_num))
  obtain rfl : x = holeSource (k, false) (p : Ambient).1 hz := Subtype.ext hx
  rw [jointPush_hole sign (k, false) _ hz hR w]
  change FiniteKinkPlumbing.localInclusion sign k (GlobalPlumbingInteriorCharts.localLift (sign k) p) = _
  congr 1
  apply localLift_eq
  change ((p : Ambient).1, (w : Plane)) = (p : Ambient)
  rw [hw]

theorem localChart_eq_sheet₂ (sign : Fin n → Bool) (k : Fin n) (p : GlobalPlumbingInteriorCharts.localSource)
    (x : SourceDisk n)
    (hx : (x : Plane) = FiniteKinkPorts.center (k, true) + KinkyPlumbing.planeTwist (sign k) (p : Ambient).2)
    (w : GlobalPlumbingPushOff.NormalDisk) (hw : (w : Plane) = KinkyPlumbing.planeTwist (sign k) (p : Ambient).1) :
    FiniteNormalGerms.localChart sign k p = jointPush sign (x, w) := by
  have hR : ‖KinkyPlumbing.planeTwist (sign k) (p : Ambient).2‖ ≤ portRadius := by
    rw [KinkyPlumbing.norm_planeTwist]; exact (localSource_snd_lt p).le
  have hz : ‖KinkyPlumbing.planeTwist (sign k) (p : Ambient).2‖ ≤ portRadius + GlobalPlumbingSeam.width :=
    hR.trans (le_add_of_nonneg_right (by rw [width_eq]; norm_num))
  obtain rfl : x = holeSource (k, true) _ hz := Subtype.ext hx
  rw [jointPush_hole sign (k, true) _ hz hR w]
  change FiniteKinkPlumbing.localInclusion sign k (GlobalPlumbingInteriorCharts.localLift (sign k) p) = _
  congr 1
  apply localLift_eq
  change KinkyPlumbing.signedSwap (sign k) (KinkyPlumbing.planeTwist (sign k) (p : Ambient).2, (w : Plane)) = (p : Ambient)
  rw [KinkyPlumbing.signedSwap_apply, hw, KinkyPlumbing.planeTwist_involutive, KinkyPlumbing.planeTwist_involutive]

theorem seam_fst_le (q : GlobalPlumbingSeam.Source) : ‖(q : Ambient).1‖ ≤ portRadius + GlobalPlumbingSeam.width :=
  q.2.2.1.le

theorem seam_fst_ne (q : GlobalPlumbingSeam.Source) : (q : Ambient).1 ≠ 0 := by
  intro h
  have hg := GlobalPlumbingSeam.source_base_gt_normal q
  rw [h, norm_zero] at hg
  norm_num [GlobalSelfPlumbing.normalRadius] at hg

theorem seamMap_eq (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (q : GlobalPlumbingSeam.Source)
    (x : SourceDisk n) (hx : (x : Plane) = FiniteKinkPorts.center a + (q : Ambient).1)
    (w : GlobalPlumbingPushOff.NormalDisk) (hw : (w : Plane) = (q : Ambient).2) :
    FiniteOrientationTransitions.finiteSeamMap sign a q = jointPush sign (x, w) := by
  obtain rfl : x = holeSource a (q : Ambient).1 (seam_fst_le q) := Subtype.ext hx
  have hcov : q ∈ GlobalPlumbingSeam.lowPiece ∪ GlobalPlumbingSeam.highPiece := by
    rw [GlobalPlumbingSeam.pieces_cover]; trivial
  rcases hcov with hl | hh
  · rw [FiniteOrientationTransitions.finiteSeamMap_low sign a ⟨q, hl⟩, jointPush_hole sign a _ (seam_fst_le q) hl w]
    congr 1
    rcases w with ⟨w, hwm⟩
    change w = (q : Ambient).2 at hw
    subst hw
    rfl
  · rw [FiniteOrientationTransitions.finiteSeamMap_high sign a ⟨q, hh⟩]
    have hc := FiniteOrientationTransitions.finiteSeamMap_high_coordinates a ⟨q, hh⟩
    obtain ⟨o, ho⟩ : ∃ o, o = FiniteKinkGeneratorTubes.translatedOutside a.1
        (FiniteOrientationTransitions.highCorridor a.2 ⟨q, hh⟩) := ⟨_, rfl⟩
    rw [← ho] at hc ⊢
    have h1 : (o.1 : Plane) = FiniteKinkPorts.center a + (q : Ambient).1 := congrArg Prod.fst hc
    have h2 : (o.2 : Plane) = (q : Ambient).2 := congrArg Prod.snd hc
    have hb : ((holeSource a (q : Ambient).1 (seam_fst_le q) : SourceDisk n) : Plane) ∈
        FiniteKinkPorts.outsideBase n := by
      change FiniteKinkPorts.center a + (q : Ambient).1 ∈ _
      rw [← h1]
      exact o.1.2
    rw [jointPush_outer sign _ hb w]
    congr 1
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (h2.trans hw.symm))

/-! ## Chart ball pieces -/

open FiniteOrientationTransitions (ChartIndex sourceSet chartMap isOpen_sourceSet isOpenEmbedding_chartMap) in
/-- A small ball around a chart point, inside the chart source and inside a given open set. -/
theorem chart_ball (sign : Fin n → Bool) (i : ChartIndex n) (p₀ : sourceSet i)
    (U : Set (FiniteKinkPlumbing.Space sign)) (hU : IsOpen U) (hp₀U : chartMap sign i p₀ ∈ U) :
    ∃ ρ₁ > 0, ∀ ρ, ρ ≤ ρ₁ → ∃ hK : ball (p₀ : Ambient) ρ ⊆ sourceSet i,
      ∀ k (hk : k ∈ ball (p₀ : Ambient) ρ), chartMap sign i ⟨k, hK hk⟩ ∈ U := by
  have hcont := (isOpenEmbedding_chartMap sign i).continuous
  have hO : IsOpen (Subtype.val '' (chartMap sign i ⁻¹' U)) :=
    (isOpen_sourceSet i).isOpenMap_subtype_val _ (hU.preimage hcont)
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.isOpen_iff.mp hO _ ⟨p₀, hp₀U, rfl⟩
  have hsub : ∀ ρ, ρ ≤ ρ₁ → ball (p₀ : Ambient) ρ ⊆ sourceSet i := fun ρ hρ k hk => by
    obtain ⟨q, -, hq⟩ := hball (ball_subset_ball hρ hk)
    rw [← hq]
    exact q.2
  refine ⟨ρ₁, hρ₁, fun ρ hρ => ⟨hsub ρ hρ, fun k hk => ?_⟩⟩
  obtain ⟨q, hqU, hq⟩ := hball (ball_subset_ball hρ hk)
  have he : (⟨k, hsub ρ hρ hk⟩ : sourceSet i) = q := Subtype.ext hq.symm
  rw [he]
  exact hqU

theorem interior_disjoint (sign : Fin n → Bool) {S : Set (FiniteKinkPlumbing.Space sign)}
    (hS : ∀ y ∈ S, y ∉ FiniteKinkBoundary.boundarySet sign) :
    Disjoint S (ActualReembeddingContract.positiveBoundary sign) ∧
      ∀ a, FiniteCorrectedOuterMark.correctedMark sign a ∈ S → ‖(a.2 : Plane)‖ < normalRadius := by
  refine ⟨?_, fun a ha => absurd (ActualStageRetainedBoundary.corrected_mem_boundary sign a) (hS _ ha)⟩
  rw [disjoint_left]
  exact fun y hy hpb => hS y hy (positiveBoundary_subset_boundary sign hpb)

open FiniteOrientationTransitions (ChartIndex sourceSet chartMap isOpen_sourceSet isOpenEmbedding_chartMap) in
/-- A chart ball, with prescribed core axes and joint-pushoff slices, is a product piece. -/
theorem chart_piece (sign : Fin n → Bool) (i : ChartIndex n) (p₀ : sourceSet i) {ρ : ℝ} (hρ : 0 < ρ)
    (hρn : ρ ≤ normalRadius) (hK : ball (p₀ : Ambient) ρ ⊆ sourceSet i) (Z₁ Z₂ : Set Plane) (hZ₁ : Z₁ ⊆ {0})
    (hZ₂ : Z₂ ⊆ {0}) (hc₁ : (0 : Plane) ∈ Z₁ → (p₀ : Ambient).1 = 0) (hc₂ : (0 : Plane) ∈ Z₂ → (p₀ : Ambient).2 = 0)
    (hcore : ∀ k ∈ ball (p₀ : Ambient) ρ, k ∈ chartCore i ↔ k.1 ∈ Z₁ ∨ k.2 ∈ Z₂)
    (hs₂ : (0 : Plane) ∈ Z₂ → ∀ z ∈ ball (p₀ : Ambient).1 ρ, z ∉ Z₁ →
      ∃ (y : SourceDisk n) (φ : Plane ≃L[ℝ] Plane), (∀ a, y ≠ sourceCenter a) ∧ (∀ w, ‖φ w‖ = ‖w‖) ∧
        ∀ (w : Plane) (hw : (z, w) ∈ ball (p₀ : Ambient) ρ) (ν : GlobalPlumbingPushOff.NormalDisk),
          (ν : Plane) = φ w → chartMap sign i ⟨(z, w), hK hw⟩ = jointPush sign (y, ν))
    (hs₁ : (0 : Plane) ∈ Z₁ → ∀ w ∈ ball (p₀ : Ambient).2 ρ, w ∉ Z₂ →
      ∃ (y : SourceDisk n) (φ : Plane ≃L[ℝ] Plane), (∀ a, y ≠ sourceCenter a) ∧ (∀ z, ‖φ z‖ = ‖z‖) ∧
        ∀ (z : Plane) (hz : (z, w) ∈ ball (p₀ : Ambient) ρ) (ν : GlobalPlumbingPushOff.NormalDisk),
          (ν : Plane) = φ z → chartMap sign i ⟨(z, w), hK hz⟩ = jointPush sign (y, ν)) :
    ∃ F : ProductPiece sign, (∀ k : ↥(F.B₁ ×ˢ F.B₂), (k : Ambient) ∈ ball (p₀ : Ambient) ρ ∧
      ∃ h, F.Φ k = chartMap sign i ⟨k, h⟩) ∧ chartMap sign i p₀ ∈ range F.Φ := by
  have hprod : ball (p₀ : Ambient) ρ = ball (p₀ : Ambient).1 ρ ×ˢ ball (p₀ : Ambient).2 ρ :=
    (ball_prod_same _ _ _).symm
  have hKS : ball (p₀ : Ambient).1 ρ ×ˢ ball (p₀ : Ambient).2 ρ ⊆ sourceSet i := by rw [← hprod]; exact hK
  let Φ : ↥(ball (p₀ : Ambient).1 ρ ×ˢ ball (p₀ : Ambient).2 ρ) → FiniteKinkPlumbing.Space sign :=
    fun k => chartMap sign i ⟨k, hKS k.2⟩
  have hinc : IsOpenEmbedding (Set.inclusion hKS) :=
    IsOpenEmbedding.of_comp _ (isOpen_sourceSet i).isOpenEmbedding_subtypeVal
      ((isOpen_ball.prod isOpen_ball).isOpenEmbedding_subtypeVal)
  have hemb : IsOpenEmbedding Φ := (isOpenEmbedding_chartMap sign i).comp hinc
  have hmem : ∀ k : ↥(ball (p₀ : Ambient).1 ρ ×ˢ ball (p₀ : Ambient).2 ρ), (k : Ambient) ∈ ball (p₀ : Ambient) ρ :=
    fun k => by rw [hprod]; exact k.2
  have hint := interior_disjoint sign (S := range Φ) (by
    rintro _ ⟨k, rfl⟩
    exact FiniteOrientationTransitions.chartMap_not_mem_boundary sign i _)
  refine ⟨⟨ball (p₀ : Ambient).1 ρ, ball (p₀ : Ambient).2 ρ, Z₁, Z₂, convex_ball _ _, convex_ball _ _, hZ₁, hZ₂,
    Φ, hemb, fun k => (chartMap_core_iff sign i _).trans (hcore _ (hmem k)),
    conn_ball_diff _ hρ hZ₁ hc₁, conn_ball_diff _ hρ hZ₂ hc₂, dense_ball_diff _ _ hZ₁, dense_ball_diff _ _ hZ₂,
    fun h0 => ⟨ρ, hρ, hρn, by rw [hc₂ h0], fun z hz hzZ => ?_⟩,
    fun h0 => ⟨ρ, hρ, hρn, by rw [hc₁ h0], fun w hw hwZ => ?_⟩, hint.1, hint.2⟩,
    fun k => ⟨hmem k, hKS k.2, rfl⟩, ⟨⟨p₀, by rw [← hprod]; exact mem_ball_self hρ⟩, rfl⟩⟩
  · obtain ⟨y, φ, hy, hφ, he⟩ := hs₂ h0 z hz hzZ
    exact ⟨y, φ, hy, hφ, fun w hw ν hν => he w (by rw [hprod]; exact hw) ν hν⟩
  · obtain ⟨y, φ, hy, hφ, he⟩ := hs₁ h0 w hw hwZ
    exact ⟨y, φ, hy, hφ, fun z hz ν hν => he z (by rw [hprod]; exact hz) ν hν⟩

/-! ## The slices in each canonical chart -/

/-- The `w`-slice through `z` of a chart map on `S` is a joint pushoff normal family. -/
def WSlice (sign : Fin n → Bool) {S T : Set Ambient} (hST : S ⊆ T) (χ : T → FiniteKinkPlumbing.Space sign)
    (z : Plane) : Prop :=
  ∃ (y : SourceDisk n) (φ : Plane ≃L[ℝ] Plane), (∀ a, y ≠ sourceCenter a) ∧ (∀ w, ‖φ w‖ = ‖w‖) ∧
    ∀ (w : Plane) (hw : (z, w) ∈ S) (ν : GlobalPlumbingPushOff.NormalDisk), (ν : Plane) = φ w →
      χ ⟨(z, w), hST hw⟩ = jointPush sign (y, ν)

/-- The `z`-slice through `w` of a chart map on `S` is a joint pushoff normal family. -/
def ZSlice (sign : Fin n → Bool) {S T : Set Ambient} (hST : S ⊆ T) (χ : T → FiniteKinkPlumbing.Space sign)
    (w : Plane) : Prop :=
  ∃ (y : SourceDisk n) (φ : Plane ≃L[ℝ] Plane), (∀ a, y ≠ sourceCenter a) ∧ (∀ z, ‖φ z‖ = ‖z‖) ∧
    ∀ (z : Plane) (hz : (z, w) ∈ S) (ν : GlobalPlumbingPushOff.NormalDisk), (ν : Plane) = φ z →
      χ ⟨(z, w), hST hz⟩ = jointPush sign (y, ν)

theorem mem_ball_of_fst {c : Ambient} {ρ : ℝ} (hρ : 0 < ρ) {z : Plane} (hz : z ∈ ball c.1 ρ) :
    (z, c.2) ∈ ball c ρ := by
  rw [← ball_prod_same]
  exact ⟨hz, mem_ball_self hρ⟩

theorem mem_ball_of_snd {c : Ambient} {ρ : ℝ} (hρ : 0 < ρ) {w : Plane} (hw : w ∈ ball c.2 ρ) :
    (c.1, w) ∈ ball c ρ := by
  rw [← ball_prod_same]
  exact ⟨mem_ball_self hρ, hw⟩

open FiniteOrientationTransitions (ChartIndex sourceSet chartMap) in
theorem outside_wslice (sign : Fin n → Bool) (p₀ : sourceSet (ChartIndex.outside (n := n))) {ρ : ℝ} (hρ : 0 < ρ)
    (hK : ball (p₀ : Ambient) ρ ⊆ sourceSet (ChartIndex.outside (n := n))) (z : Plane)
    (hz : z ∈ ball (p₀ : Ambient).1 ρ) : WSlice sign hK (chartMap sign ChartIndex.outside) z := by
  have hfree : z ∈ FiniteKinkAtlas.freeBase n := (hK (mem_ball_of_fst hρ hz)).1
  refine ⟨⟨z, mem_closedBall_zero_iff.mpr hfree.1.le⟩, ContinuousLinearEquiv.refl ℝ Plane, fun a ha => ?_,
    fun _ => rfl, fun w hw ν hν => outsideChart_eq sign ⟨(z, w), hK hw⟩ _ rfl ν hν⟩
  have h := hfree.2 a
  rw [show z = FiniteKinkPorts.center a from congrArg Subtype.val ha, dist_self] at h
  norm_num [GlobalSelfPlumbing.portRadius] at h

open FiniteOrientationTransitions (ChartIndex sourceSet chartMap) in
theorem seam_wslice (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p₀ : sourceSet (ChartIndex.seam a))
    {ρ : ℝ} (hρ : 0 < ρ) (hK : ball (p₀ : Ambient) ρ ⊆ sourceSet (ChartIndex.seam a)) (z : Plane)
    (hz : z ∈ ball (p₀ : Ambient).1 ρ) : WSlice sign hK (chartMap sign (ChartIndex.seam a)) z := by
  let q : GlobalPlumbingSeam.Source := ⟨(z, (p₀ : Ambient).2), hK (mem_ball_of_fst hρ hz)⟩
  refine ⟨holeSource a z (seam_fst_le q), ContinuousLinearEquiv.refl ℝ Plane,
    holeSource_ne a z (seam_fst_le q) (seam_fst_ne q), fun _ => rfl,
    fun w hw ν hν => seamMap_eq sign a ⟨(z, w), hK hw⟩ _ rfl ν hν⟩

open FiniteOrientationTransitions (ChartIndex sourceSet chartMap) in
theorem local_wslice (sign : Fin n → Bool) (k : Fin n) (p₀ : sourceSet (ChartIndex.localPiece k)) {ρ : ℝ}
    (hρ : 0 < ρ) (hK : ball (p₀ : Ambient) ρ ⊆ sourceSet (ChartIndex.localPiece k)) (z : Plane)
    (hz : z ∈ ball (p₀ : Ambient).1 ρ) (hz0 : z ≠ 0) :
    WSlice sign hK (chartMap sign (ChartIndex.localPiece k)) z := by
  let q : GlobalPlumbingInteriorCharts.localSource := ⟨(z, (p₀ : Ambient).2), hK (mem_ball_of_fst hρ hz)⟩
  have hR : ‖z‖ ≤ portRadius := (localSource_fst_lt q).le
  have hzw : ‖z‖ ≤ portRadius + GlobalPlumbingSeam.width :=
    hR.trans (le_add_of_nonneg_right (by rw [width_eq]; norm_num))
  refine ⟨holeSource (k, false) z hzw, ContinuousLinearEquiv.refl ℝ Plane, holeSource_ne _ z hzw hz0,
    fun _ => rfl, fun w hw ν hν => localChart_eq_sheet₁ sign k ⟨(z, w), hK hw⟩ _ rfl ν hν⟩

open FiniteOrientationTransitions (ChartIndex sourceSet chartMap) in
theorem local_zslice (sign : Fin n → Bool) (k : Fin n) (p₀ : sourceSet (ChartIndex.localPiece k)) {ρ : ℝ}
    (hρ : 0 < ρ) (hK : ball (p₀ : Ambient) ρ ⊆ sourceSet (ChartIndex.localPiece k)) (w : Plane)
    (hw : w ∈ ball (p₀ : Ambient).2 ρ) (hw0 : w ≠ 0) :
    ZSlice sign hK (chartMap sign (ChartIndex.localPiece k)) w := by
  let q : GlobalPlumbingInteriorCharts.localSource := ⟨((p₀ : Ambient).1, w), hK (mem_ball_of_snd hρ hw)⟩
  have hR : ‖KinkyPlumbing.planeTwist (sign k) w‖ ≤ portRadius := by
    rw [KinkyPlumbing.norm_planeTwist]; exact (localSource_snd_lt q).le
  have hzw : ‖KinkyPlumbing.planeTwist (sign k) w‖ ≤ portRadius + GlobalPlumbingSeam.width :=
    hR.trans (le_add_of_nonneg_right (by rw [width_eq]; norm_num))
  have hne : KinkyPlumbing.planeTwist (sign k) w ≠ 0 := fun h =>
    hw0 ((KinkyPlumbing.planeTwist (sign k)).injective (h.trans (map_zero _).symm))
  refine ⟨holeSource (k, true) _ hzw, KinkyPlumbing.planeTwist (sign k), holeSource_ne _ _ hzw hne,
    KinkyPlumbing.norm_planeTwist (sign k), fun z hz ν hν => localChart_eq_sheet₂ sign k ⟨(z, w), hK hz⟩ _ rfl ν hν⟩

/-! ## Interior core points -/

open FiniteOrientationTransitions (ChartIndex sourceSet chartMap) in
/-- **Product pieces at interior core points**, inside any neighbourhood. -/
theorem interior_productPiece (sign : Fin n → Bool) (x : FiniteKinkPlumbing.Space sign)
    (hx : x ∈ FiniteKinkRetraction.coreSet sign) (hb : x ∉ FiniteKinkBoundary.boundarySet sign)
    (U : Set (FiniteKinkPlumbing.Space sign)) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ F : ProductPiece sign, x ∈ range F.Φ ∧ range F.Φ ⊆ U := by
  obtain ⟨i, p₀, rfl⟩ := FiniteOrientationTransitions.exists_chartMap sign x hb
  have hp₀ := (chartMap_core_iff sign i p₀).mp hx
  obtain ⟨ρ₁, hρ₁, hU'⟩ := chart_ball sign i p₀ U hU hxU
  let m1 : ℝ := if (p₀ : Ambient).1 = 0 then 1 else ‖(p₀ : Ambient).1‖
  let m2 : ℝ := if (p₀ : Ambient).2 = 0 then 1 else ‖(p₀ : Ambient).2‖
  have hm1 : 0 < m1 := by
    by_cases h : (p₀ : Ambient).1 = 0
    · simp [m1, h]
    · simp only [m1, h, ite_false]; exact norm_pos_iff.mpr h
  have hm2 : 0 < m2 := by
    by_cases h : (p₀ : Ambient).2 = 0
    · simp [m2, h]
    · simp only [m2, h, ite_false]; exact norm_pos_iff.mpr h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min ρ₁ (min (1 / 16) (min m1 m2)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρ₁' : ρ ≤ ρ₁ := hρdef ▸ min_le_left _ _
  have hρn : ρ ≤ normalRadius :=
    (hρdef ▸ (min_le_right _ _).trans (min_le_left _ _) : ρ ≤ 1 / 16).trans
      (by norm_num [GlobalSelfPlumbing.normalRadius])
  have hρ1 : (p₀ : Ambient).1 ≠ 0 → ρ ≤ ‖(p₀ : Ambient).1‖ := fun h => by
    have : ρ ≤ m1 := hρdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    simpa [m1, h] using this
  have hρ2 : (p₀ : Ambient).2 ≠ 0 → ρ ≤ ‖(p₀ : Ambient).2‖ := fun h => by
    have : ρ ≤ m2 := hρdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    simpa [m2, h] using this
  have hax1 : ∀ z ∈ ball (p₀ : Ambient).1 ρ, (p₀ : Ambient).1 ≠ 0 → z ≠ 0 := fun z hz h hz0 => by
    rw [hz0, mem_ball, dist_comm, dist_zero_right] at hz
    exact absurd (hρ1 h) (not_le.mpr hz)
  have hax2 : ∀ w ∈ ball (p₀ : Ambient).2 ρ, (p₀ : Ambient).2 ≠ 0 → w ≠ 0 := fun w hw h hw0 => by
    rw [hw0, mem_ball, dist_comm, dist_zero_right] at hw
    exact absurd (hρ2 h) (not_le.mpr hw)
  obtain ⟨hK, hKU⟩ := hU' ρ hρ₁'
  have finish : ∀ F : ProductPiece sign, (∀ k : ↥(F.B₁ ×ˢ F.B₂), (k : Ambient) ∈ ball (p₀ : Ambient) ρ ∧
      ∃ h, F.Φ k = chartMap sign i ⟨k, h⟩) → chartMap sign i p₀ ∈ range F.Φ →
      ∃ F : ProductPiece sign, chartMap sign i p₀ ∈ range F.Φ ∧ range F.Φ ⊆ U := by
    intro F hF hx'
    refine ⟨F, hx', ?_⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨hk, h, he⟩ := hF k
    rw [he]
    exact hKU _ hk
  cases i with
  | outside =>
    have h0 : (p₀ : Ambient).2 = 0 := hp₀
    obtain ⟨F, hF, hx'⟩ := chart_piece sign ChartIndex.outside p₀ hρ hρn hK ∅ {0} (empty_subset _) subset_rfl
      (fun h => h.elim) (fun _ => h0) (fun k _ => by simp [chartCore])
      (fun _ z hz _ => outside_wslice sign p₀ hρ hK z hz) (fun h => h.elim)
    exact finish F hF hx'
  | seam a =>
    have h0 : (p₀ : Ambient).2 = 0 := hp₀
    obtain ⟨F, hF, hx'⟩ := chart_piece sign (ChartIndex.seam a) p₀ hρ hρn hK ∅ {0} (empty_subset _) subset_rfl
      (fun h => h.elim) (fun _ => h0) (fun k _ => by simp [chartCore])
      (fun _ z hz _ => seam_wslice sign a p₀ hρ hK z hz) (fun h => h.elim)
    exact finish F hF hx'
  | localPiece k =>
    obtain ⟨F, hF, hx'⟩ := chart_piece sign (ChartIndex.localPiece k) p₀ hρ hρn hK
      {z | z = 0 ∧ (p₀ : Ambient).1 = 0} {w | w = 0 ∧ (p₀ : Ambient).2 = 0}
      (fun z hz => hz.1) (fun w hw => hw.1) (fun h => h.2) (fun h => h.2)
      (fun q hq => by
        rw [← ball_prod_same] at hq
        change q.1 = 0 ∨ q.2 = 0 ↔ (q.1 = 0 ∧ (p₀ : Ambient).1 = 0) ∨ (q.2 = 0 ∧ (p₀ : Ambient).2 = 0)
        constructor
        · rintro (h | h)
          · refine Or.inl ⟨h, ?_⟩
            by_contra hne
            exact hax1 q.1 hq.1 hne h
          · refine Or.inr ⟨h, ?_⟩
            by_contra hne
            exact hax2 q.2 hq.2 hne h
        · rintro (h | h)
          · exact Or.inl h.1
          · exact Or.inr h.1)
      (fun _ z hz hzZ => local_wslice sign k p₀ hρ hK z hz (fun hz0 => by
        by_cases hp : (p₀ : Ambient).1 = 0
        · exact hzZ ⟨hz0, hp⟩
        · exact hax1 z hz hp hz0))
      (fun _ w hw hwZ => local_zslice sign k p₀ hρ hK w hw (fun hw0 => by
        by_cases hp : (p₀ : Ambient).2 = 0
        · exact hwZ ⟨hw0, hp⟩
        · exact hax2 w hw hp hw0))
    exact finish F hF hx'

/-! ## Boundary core points: the outer band -/

/-- **Product pieces at the core boundary circle**, inside any neighbourhood. -/
theorem band_productPiece (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n) (ho : (o.2 : Plane) = 0)
    (hR : ‖(o.1 : Plane)‖ = FiniteKinkPorts.outerRadius n) (U : Set (FiniteKinkPlumbing.Space sign))
    (hU : IsOpen U) (hoU : FiniteKinkPlumbing.outsideInclusion sign o ∈ U) :
    ∃ F : ProductPiece sign, FiniteKinkPlumbing.outsideInclusion sign o ∈ range F.Φ ∧ range F.Φ ⊆ U := by
  have hpre : IsOpen (FiniteKinkPlumbing.outsideInclusion sign ⁻¹' U) :=
    hU.preimage (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hpre o hoU
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (1 / 16) ε := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρ16 : ρ ≤ 1 / 16 := hρdef ▸ min_le_left _ _
  have hρε : ρ ≤ ε := hρdef ▸ min_le_right _ _
  have hρn : ρ < normalRadius := lt_of_le_of_lt hρ16 (by norm_num [GlobalSelfPlumbing.normalRadius])
  let A : Set Plane := closedBall 0 (FiniteKinkPorts.outerRadius n) ∩ ball (o.1 : Plane) ρ
  let K : Set Ambient := A ×ˢ ball (0 : Plane) ρ
  have hband : ∀ z ∈ A, FiniteKinkPorts.bandRadius n < ‖z‖ := by
    intro z hz
    have h2 : dist z (o.1 : Plane) < ρ := hz.2
    have ht := norm_sub_norm_le (o.1 : Plane) z
    rw [← dist_eq_norm, dist_comm] at ht
    dsimp [FiniteKinkPorts.bandRadius]
    linarith
  have hbaseA : ∀ z ∈ A, z ∈ FiniteKinkPorts.outsideBase n := fun z hz =>
    FiniteKinkPorts.outer_band_mem_base (mem_closedBall_zero_iff.mp hz.1) (hband z hz).le
  have hbase : ∀ k : K, (k : Ambient).1 ∈ FiniteKinkPorts.outsideBase n := fun k => hbaseA _ k.2.1
  have hnorm : ∀ k : K, (k : Ambient).2 ∈ closedBall (0 : Plane) normalRadius := fun k =>
    mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp k.2.2).le.trans hρn.le)
  let outPt : K → FiniteKinkPorts.Outside n := fun k => (⟨(k : Ambient).1, hbase k⟩, ⟨(k : Ambient).2, hnorm k⟩)
  have hbandK : ∀ k : K, outPt k ∈ FiniteKinkPlumbing.outerOpen n := fun k => hband _ k.2.1
  let ι : K → FiniteKinkPlumbing.outerOpen n := fun k => ⟨outPt k, hbandK k⟩
  have hιc : Continuous ι := by
    apply Continuous.subtype_mk
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  let coord : FiniteKinkPlumbing.outerOpen n → Ambient := fun x => ((x.1.1 : Plane), (x.1.2 : Plane))
  have hcoord : Continuous coord :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hιemb : IsEmbedding ι := IsEmbedding.of_comp hιc hcoord IsEmbedding.subtypeVal
  have hιrange : range ι = coord ⁻¹' (ball (o.1 : Plane) ρ ×ˢ ball (0 : Plane) ρ) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.2.1.2, k.2.2⟩
    · intro hx
      have hxK : coord x ∈ K := ⟨⟨x.1.1.2.1, hx.1⟩, hx.2⟩
      exact ⟨⟨coord x, hxK⟩, rfl⟩
  have hιopen : IsOpenEmbedding ι :=
    ⟨hιemb, hιrange ▸ (isOpen_ball.prod isOpen_ball).preimage hcoord⟩
  let Φ : K → FiniteKinkPlumbing.Space sign := FiniteKinkPlumbing.outerOpenMap sign ∘ ι
  have hemb : IsOpenEmbedding Φ := (FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap sign).comp hιopen
  have hAconv : Convex ℝ A := (convex_closedBall _ _).inter (convex_ball _ _)
  have hoA : (o.1 : Plane) ∈ A := ⟨o.1.2.1, mem_ball_self hρ⟩
  have hPB : Disjoint (range Φ) (ActualReembeddingContract.positiveBoundary sign) := by
    apply Disjoint.closure_right _ hemb.isOpen_range
    rw [disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨hb, hneg⟩
    have hk : outPt k ∈ FiniteKinkBoundary.outsideBoundary :=
      (FiniteKinkBoundary.outsideInclusion_mem_iff sign _).mp hb
    have hk2 : ‖(k : Ambient).2‖ < normalRadius := (mem_ball_zero_iff.mp k.2.2).trans hρn
    have hk1 : ‖(k : Ambient).1‖ = FiniteKinkPorts.outerRadius n := by
      apply le_antisymm (mem_closedBall_zero_iff.mp k.2.1.1)
      by_contra hlt
      exact hk ⟨lt_of_not_ge hlt, hk2⟩
    apply hneg
    let b : FiniteKinkPorts.OuterTorus n :=
      (⟨(k : Ambient).1, mem_sphere_zero_iff_norm.mpr hk1⟩, ⟨(k : Ambient).2, hnorm k⟩)
    refine ⟨(FiniteCorrectedOuterMark.markingTwist sign).symm b, ?_⟩
    change FiniteKinkPlumbing.outerMark sign
      ((FiniteCorrectedOuterMark.markingTwist sign) ((FiniteCorrectedOuterMark.markingTwist sign).symm b)) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  have hneg : ∀ a, FiniteCorrectedOuterMark.correctedMark sign a ∈ range Φ → ‖(a.2 : Plane)‖ < normalRadius := by
    rintro a ⟨k, hk⟩
    have he : FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign a) = outPt k :=
      (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective hk.symm
    have h2 := congrArg (fun x : FiniteKinkPorts.Outside n => ‖(x.2 : Plane)‖) he
    change ‖((FiniteCorrectedOuterMark.markingTwist sign a).2 : Plane)‖ = ‖(k : Ambient).2‖ at h2
    rw [FiniteCorrectedOuterMark.markingTwist_norm] at h2
    rw [h2]
    exact (mem_ball_zero_iff.mp k.2.2).trans hρn
  let F : ProductPiece sign :=
    { B₁ := A, B₂ := ball (0 : Plane) ρ, Z₁ := ∅, Z₂ := {0}, convex₁ := hAconv, convex₂ := convex_ball _ _,
      hZ₁ := empty_subset _, hZ₂ := subset_rfl, Φ := Φ, emb := hemb,
      core := fun k => (outside_core_iff sign (outPt k)).trans (by
        change (k : Ambient).2 = 0 ↔ (k : Ambient).1 ∈ (∅ : Set Plane) ∨ (k : Ambient).2 ∈ ({0} : Set Plane)
        simp),
      conn₁ := by rw [sdiff_empty]; exact hAconv.isPathConnected ⟨_, hoA⟩,
      conn₂ := conn_ball_diff 0 hρ subset_rfl (fun _ => rfl),
      dense₁ := dense_convex_diff_empty A,
      dense₂ := dense_ball_diff 0 ρ subset_rfl,
      slice₂ := fun _ => ⟨ρ, hρ, hρn.le, rfl, fun z hz _ =>
        ⟨⟨z, hz.1⟩, ContinuousLinearEquiv.refl ℝ Plane, ne_center_of_mem_outsideBase (hbaseA z hz),
          fun _ => rfl, fun w hw ν hν => by
            rw [jointPush_outer sign ⟨z, hz.1⟩ (hbaseA z hz) ν]
            change FiniteKinkPlumbing.outsideInclusion sign (outPt ⟨(z, w), hw⟩) = _
            congr 1
            exact Prod.ext rfl (Subtype.ext hν.symm)⟩⟩,
      slice₁ := fun h => h.elim,
      PB := hPB,
      neg := hneg }
  have hoK : ((o.1 : Plane), (o.2 : Plane)) ∈ K := ⟨hoA, by rw [ho]; exact mem_ball_self hρ⟩
  refine ⟨F, ⟨⟨_, hoK⟩, rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  apply hεU
  change dist (outPt k) o < ε
  rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq]
  refine ⟨lt_of_lt_of_le k.2.1.2 hρε, ?_⟩
  change dist (k : Ambient).2 (o.2 : Plane) < ε
  rw [ho, dist_zero_right]
  exact lt_of_lt_of_le (mem_ball_zero_iff.mp k.2.2) hρε

/-- **Product pieces at every core point**, inside any neighbourhood. -/
theorem core_productPiece (sign : Fin n → Bool) (x : FiniteKinkPlumbing.Space sign)
    (hx : x ∈ FiniteKinkRetraction.coreSet sign) (U : Set (FiniteKinkPlumbing.Space sign)) (hU : IsOpen U)
    (hxU : x ∈ U) : ∃ F : ProductPiece sign, x ∈ range F.Φ ∧ range F.Φ ⊆ U := by
  by_cases hb : x ∈ FiniteKinkBoundary.boundarySet sign
  · rcases hx with ⟨o, ho, rfl⟩ | ⟨q, hq, rfl⟩
    · have hob := (FiniteKinkBoundary.outsideInclusion_mem_iff sign o).mp hb
      have ho' : (o.2 : Plane) = 0 := ho
      have hR : ‖(o.1 : Plane)‖ = FiniteKinkPorts.outerRadius n := by
        apply le_antisymm (mem_closedBall_zero_iff.mp o.1.2.1)
        by_contra hlt
        apply hob
        refine ⟨lt_of_not_ge hlt, ?_⟩
        rw [ho', norm_zero]
        norm_num [GlobalSelfPlumbing.normalRadius]
      exact band_productPiece sign o ho' hR U hU hxU
    · exfalso
      have hqb := (FiniteKinkBoundary.localBoundary_iff sign q).mp
        ((FiniteKinkBoundary.localsInclusion_mem_iff sign q).mp hb)
      have hnr : (0 : ℝ) < normalRadius := by norm_num [GlobalSelfPlumbing.normalRadius]
      rcases hq with h | h
      · have := hqb.1
        rw [h, norm_zero] at this
        linarith
      · have := hqb.2
        rw [h, norm_zero] at this
        linarith
  · exact interior_productPiece sign x hx hb U hU hxU

end Poincare4D.ActualLowSpinePi1Proof

#print axioms Poincare4D.ActualLowSpinePi1Proof.core_productPiece
