import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1B_Level4Gauge4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_LocalStageAttach4D
import Submission.P4D.Poincare4DModern.Core.OAIV3RegularLatitudeProducer4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Manifold-side Level 4: local resolution in arbitrarily small chart rooms,
and the normal-plane transition law in a common system of collar coordinates.
The existence of global compatible resolution charts for an arbitrary V3
dual is NOT an assumption hidden in these lemmas. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Function Filter Topology
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Simultaneous local resolution in disjoint chart rooms. The outside part
of the original surface is not moved by this operation. Each inserted annulus
and meridional disk is injectively parametrized, and its intersection with
the entire replacement carrier is exactly its rim. The hypothesis on the
outside part ensures no unaccounted sheet runs through the surgery rooms. -/
theorem swarm_level4_local_resolution_family
    {M I : Type*} (S : Set M) (B : I → Set M)
    (χ : I → complexTwoSpace → M) (t r : I → ℝ)
    (ht : ∀ i, 0 < t i) (htr : ∀ i, t i ≤ r i)
    (hχ : ∀ i, InjOn (χ i) (Metric.closedBall 0 (r i + r i)))
    (hroom : ∀ i, χ i '' Metric.closedBall 0 (r i + r i) ⊆ B i)
    (hpair : Pairwise (fun i j => Disjoint (B i) (B j)))
    (U : Set M) (hS : S ⊆ U) (hBU : ∀ i, B i ⊆ U) :
    let R i := (χ i ∘ resolutionCylinder (t i)) '' closedStrip (r i)
    let D i := (χ i ∘ capParam (t i)) '' closedUnitDisk
    let T := (S \ ⋃ i, B i) ∪ ⋃ i, R i
    T ⊆ U ∧ (∀ i, D i ⊆ U) ∧
    (∀ i, InjOn (χ i ∘ resolutionCylinder (t i)) (closedStrip (r i))) ∧
    (∀ i, InjOn (χ i ∘ capParam (t i)) closedUnitDisk) ∧
    Pairwise (fun i j => Disjoint (D i) (D j)) ∧
    (∀ i, T ∩ D i = range (fun u : unitCircle => χ i (capParam (t i) u.1))) ∧
    T \ (⋃ i, B i) = S \ (⋃ i, B i) := by
  dsimp only
  let R i := (χ i ∘ resolutionCylinder (t i)) '' closedStrip (r i)
  let D i := (χ i ∘ capParam (t i)) '' closedUnitDisk
  have hR (i : I) : R i ⊆ B i := by
    rintro _ ⟨x,hx,rfl⟩
    exact hroom i ⟨_,mem_closedBall_zero_iff.mpr
      ((norm_resolutionCylinder_le (ht i) x).trans (add_le_add hx (htr i))),rfl⟩
  have hD (i : I) : D i ⊆ B i := by
    rintro _ ⟨z,hz,rfl⟩
    exact hroom i ⟨_,mem_closedBall_zero_iff.mpr
      ((norm_capParam_le (ht i) hz).trans (by linarith [ht i,htr i])),rfl⟩
  have H (i : I) := swarm_local_resolved_cap (χ i) (ht i) (htr i) (hχ i)
  refine ⟨union_subset (sdiff_subset.trans hS) (iUnion_subset fun i => (hR i).trans (hBU i)),
    fun i => (hD i).trans (hBU i),fun i => (H i).1,fun i => (H i).2.1,
    fun i j hij => (hpair hij).mono (hD i) (hD j),?_,?_⟩
  · intro i
    change ((S \ ⋃ i, B i) ∪ ⋃ j, R j) ∩ D i = _
    rw [← (H i).2.2]
    apply Subset.antisymm
    · rintro x ⟨hx,hd⟩
      rcases hx with hx | hx
      · exact (hx.2 (mem_iUnion.mpr ⟨i,hD i hd⟩)).elim
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        by_cases e : j = i
        · exact ⟨e ▸ hj,hd⟩
        · exact (disjoint_left.mp (hpair e) (hR j hj) (hD i hd)).elim
    · exact fun x hx => ⟨Or.inr (mem_iUnion.mpr ⟨i,hx.1⟩),hx.2⟩
  · ext x
    constructor
    · rintro ⟨hx,hout⟩
      rcases hx with hx | hx
      · exact hx
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact (hout (mem_iUnion.mpr ⟨i,hR i hi⟩)).elim
    · exact fun hx => ⟨Or.inl hx,hx.2⟩


/-- Data of a slit surface with isolated two-sheet charts into an arbitrary
metric target. The source is OAI's compact surface with one handle per site.
The chart radius may be reduced without changing the given slit model.
This is the precise source/target chart input, not a claim that the V3
handoff already supplies it. -/
structure SwarmLevel4SlitCharts {M : Type} [MetricSpace M]
    (C : HandleSites) (f : C.ambientSurface → M)
    (χ : ScaledDisk → complexTwoSpace → M) (U : Set M) (r : ℝ) : Prop where
  radius_pos : 0 < r
  radius_lt : r < 1 / 4
  f_cont : Continuous f
  f_inj : InjOn f C.slitsᶜ
  chart_cont : ∀ p ∈ C.sites, Continuous (χ p)
  chart_inj : ∀ p ∈ C.sites, InjOn (χ p) (Metric.closedBall 0 (r+r))
  source_chart : ∀ p ∈ C.sites, ∀ x ∈ closedStrip r, cylinderParam x ∈ torusChartSource
  cone : ∀ p ∈ C.sites, ∀ x ∈ closedStrip r,
    f (C.cylinderMap p x) = χ p (resolutionCylinder 0 x)
  chart_room : ∀ p ∈ C.sites, χ p '' Metric.closedBall 0 (r+r) ⊆ U
  chart_pair : C.sites.PairwiseDisjoint
    (fun p => χ p '' Metric.closedBall 0 (r+r))
  center_clear : ∀ p ∈ C.sites, ∀ x ∈ C.stripExterior r, f x ≠ χ p 0

namespace SwarmLevel4SlitCharts

variable {M : Type} [MetricSpace M] {C : HandleSites}
    {f : C.ambientSurface → M} {χ : ScaledDisk → complexTwoSpace → M}
    {U : Set M} {r : ℝ} (H : SwarmLevel4SlitCharts C f χ U r)

include H

private theorem cylinder_eq {p q : ScaledDisk} (hp : p ∈ C.sites) (hq : q ∈ C.sites)
    {x y : openCylinder} (hx : x ∈ closedStrip r) (hy : y ∈ closedStrip r)
    (he : C.cylinderMap p x = C.cylinderMap q y) : p = q ∧ x = y := by
  have h := C.torusInclusion_eq hp hq (H.source_chart p hp x hx) (H.source_chart q hq y hy) he
  have hs := congrArg Prod.fst h.2
  have hd := congrArg Prod.snd h.2
  have hclose : |x.2 - y.2| < 1 := by
    rcases abs_le.mp (show |x.2| ≤ r from hx) with ⟨a,b⟩
    rcases abs_le.mp (show |y.2| ≤ r from hy) with ⟨c,d⟩
    exact abs_lt.mpr ⟨by linarith [H.radius_lt],by linarith [H.radius_lt]⟩
  exact ⟨h.1,Prod.ext hs ((circleParam_eq_of_close hclose).mp hd)⟩

private theorem cylinder_diffeo {p : ScaledDisk} (hp : p ∈ C.sites) :
    DiffeoOn (C.cylinderMap p) (closedStrip r) :=
  ⟨fun x hx => (cylinderParam_localDiffeoAt _).join
    ((C.diffeoOn_torusInclusion hp).localDiffeoAt _ (H.source_chart p hp x hx)),
    fun _ hx _ hy he => (H.cylinder_eq hp hp hx hy he).2⟩

/-- The compact fixed exterior allows one positive resolution scale that
works simultaneously at every handle site. No ambient Euclidean chart
covering all sites is required. -/
theorem exists_small_scale :
    ∃ t : ℝ, 0 < t ∧ t < r ∧
      ∀ p ∈ C.sites, ∀ x ∈ C.stripExterior r, ∀ z : complexTwoSpace,
        ‖z‖ ≤ t+t → f x ≠ χ p z := by
  have hc : IsCompact (C.stripExterior r) :=
    (isOpen_biUnion fun p hp => ((H.cylinder_diffeo hp).mono
      (show openStrip r ⊆ closedStrip r from fun x (hx : |x.2| < r) => hx.le)).image
      (openStrip_open r)).isClosed_compl.isCompact
  have hf := hc.image H.f_cont
  have ha : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ C.sites, ∀ x ∈ C.stripExterior r,
      ∀ z : complexTwoSpace, ‖z‖ ≤ t+t → f x ≠ χ p z := by
    apply (eventually_all_finite C.finite).mpr
    intro p hp
    have hn : χ p 0 ∉ f '' C.stripExterior r := by
      rintro ⟨x,hx,he⟩
      exact H.center_clear p hp x hx he
    obtain ⟨e,he,hm⟩ := nhds_basis_closedBall.mem_iff.mp
      ((H.chart_cont p hp).continuousAt (hf.isClosed.isOpen_compl.mem_nhds hn))
    exact (eventually_lt_nhds (half_pos he)).mono fun t ht x hx z hz heq =>
      hm (mem_closedBall_zero_iff.mpr (hz.trans (by linarith))) (heq ▸ mem_image_of_mem f hx)
  obtain ⟨t,ht,hr,ha⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds ((eventually_lt_nhds H.radius_pos).and ha))).exists
  exact ⟨t,ht,hr,ha⟩

/-- Global embedding after the simultaneous chart-local replacements.
The annular formulas match the original cones on their overlap,
so the proof gives a single continuous injective map on the compact
surface, not merely a disjoint family of subsets. The local germs on
the surgery cylinders are explicit. Smoothness of the ambient chart
and the unchanged exterior must be supplied separately when using this
topological gluing lemma in the smooth category. -/
theorem exists_embedded_resolution :
    ∃ (t : ℝ) (g : C.ambientSurface → M) (d : ScaledDisk → ℂ → M),
      0 < t ∧ t < r ∧ IsEmbedding g ∧
      (∀ p ∈ C.sites, d p = χ p ∘ capParam t) ∧
      (∀ p ∈ C.sites, ∀ x ∈ closedStrip r,
        g (C.cylinderMap p x) = χ p (resolutionCylinder t x)) ∧
      (∀ x ∉ LocalResolution.resolvedRegion C t, g =ᶠ[𝓝 x] f) ∧
      (∀ p ∈ C.sites, IsEmbedding (fun z : closedUnitDisk => d p z.1)) ∧
      C.sites.PairwiseDisjoint (fun p => d p '' closedUnitDisk) ∧
      (∀ p ∈ C.sites, ∀ x, ∀ z ∈ closedUnitDisk, g x = d p z →
        ∃ u : unitCircle, x = C.generatingCircle p .first u ∧ z = u.1) ∧
      (∀ p ∈ C.sites, d p '' closedUnitDisk ⊆ U) ∧
      range g ⊆ range f ∪ U ∧
      range g \ U = range f \ U := by
  classical
  obtain ⟨t,ht,htr,havoid⟩ := H.exists_small_scale
  let R := LocalResolution.resolvedRegion C t
  let g (x : C.ambientSurface) : M :=
    if h : ∃ y : ScaledDisk × openCylinder,
      y.1 ∈ C.sites ∧ y.2 ∈ closedStrip t ∧ C.cylinderMap y.1 y.2 = x
    then χ h.choose.1 (resolutionCylinder t h.choose.2) else f x
  let d (p : ScaledDisk) := χ p ∘ capParam t
  have hmono : closedStrip t ⊆ closedStrip r := fun x (hx : |x.2| ≤ t) => hx.trans htr.le
  have hRc : IsCompact R := C.finite.isCompact_biUnion fun p hp =>
    (isCompact_closedStrip t).image_of_continuousOn ((H.cylinder_diffeo hp).cont.mono hmono)
  have hoff (x) (hx : x ∉ R) : g =ᶠ[𝓝 x] f := by
    filter_upwards [hRc.isClosed.isOpen_compl.eventually_mem hx] with y hy
    exact dite_eq_right fun ⟨q,hq,hz,he⟩ => hy (mem_iUnion₂.mpr ⟨q.1,hq,q.2,hz,he⟩)
  have hstrip (p) (hp : p ∈ C.sites) (x : openCylinder) (hx : x ∈ closedStrip r) :
      g (C.cylinderMap p x) = χ p (resolutionCylinder t x) := by
    unfold g
    split
    next ha =>
      obtain ⟨hq,hz,he⟩ := ha.choose_spec
      obtain ⟨e1,e2⟩ := H.cylinder_eq hq hp (hmono hz) hx he
      rw [e1,e2]
    next hn =>
      have hxt : t < |x.2| := lt_of_not_ge fun hv => hn ⟨(p,x),hp,hv,rfl⟩
      rw [H.cone p hp x hx,resolutionCylinder_of_cone ht hxt.le]
  have hball (x : openCylinder) (hx : x ∈ closedStrip r) :
      resolutionCylinder t x ∈ Metric.closedBall 0 (r+r) :=
    mem_closedBall_zero_iff.mpr ((norm_resolutionCylinder_le ht x).trans (add_le_add hx htr.le))
  have hcap (z : ℂ) (hz : z ∈ closedUnitDisk) :
      capParam t z ∈ Metric.closedBall 0 (r+r) :=
    mem_closedBall_zero_iff.mpr ((norm_capParam_le ht hz).trans (by linarith))
  have hExt : C.stripExterior r ⊆ Rᶜ := by
    apply compl_subset_compl.mpr
    exact iUnion₂_mono fun _ _ => image_mono (fun x (hx : |x.2| ≤ t) => hx.trans_lt htr)
  have hpre (p) (hp : p ∈ C.sites) (x : C.ambientSurface)
      (z : complexTwoSpace) (hz : ‖z‖ ≤ t+t) (he : g x = χ p z) :
      ∃ b : openCylinder, x = C.cylinderMap p b ∧ resolutionCylinder t b = z := by
    have hn : x ∉ C.stripExterior r := fun hx =>
      havoid p hp x hx z hz (((hoff x (hExt hx)).eq_of_nhds).symm.trans he)
    obtain ⟨q,hq,b,hb,rfl⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp hn)
    have hb' : b ∈ closedStrip r := (show |b.2| < r from hb).le
    rw [hstrip q hq b hb'] at he
    have hz' : z ∈ Metric.closedBall 0 (r+r) := mem_closedBall_zero_iff.mpr (hz.trans (by linarith))
    by_cases hqp : q = p
    · subst q
      exact ⟨b,rfl,H.chart_inj p hp (hball b hb') hz' he⟩
    · exact (disjoint_left.mp (H.chart_pair hq hp hqp)
        ⟨_,hball b hb',rfl⟩ ⟨z,hz',he.symm⟩).elim
  have hinj : Injective g := by
    intro x y he
    have hRinj (x y : C.ambientSurface) (hy : y ∈ R) (hxy : g x = g y) : x = y := by
      obtain ⟨p,hp,b,hb,rfl⟩ := mem_iUnion₂.mp hy
      have hz := (norm_resolutionCylinder_le ht b).trans (add_le_add hb le_rfl)
      obtain ⟨c,rfl,hc⟩ := hpre p hp x (resolutionCylinder t b) hz
        (hxy.trans (hstrip p hp b (hmono hb)))
      exact congrArg (C.cylinderMap p) ((resolutionCylinder_embeddingOn ht).injOn trivial trivial hc)
    by_cases hy : y ∈ R
    · exact hRinj x y hy he
    by_cases hx : x ∈ R
    · exact (hRinj y x hx he.symm).symm
    rw [(hoff x hx).eq_of_nhds,(hoff y hy).eq_of_nhds] at he
    have hslit : C.slits ⊆ R := by
      rw [C.slits_range]
      exact iUnion₂_mono fun p _ => by
        rintro _ ⟨u,rfl⟩
        exact ⟨(u,0),by simpa using ht.le,C.cylinderMap_zero p u⟩
    exact H.f_inj (fun h => hx (hslit h)) (fun h => hy (hslit h)) he
  have hcont : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ R
    · obtain ⟨p,hp,b,hb,rfl⟩ := mem_iUnion₂.mp hx
      obtain ⟨inv,hi⟩ := ((H.cylinder_diffeo hp).localDiffeoAt _ (hmono hb)).inverseGerms
      have hbc : ContinuousAt (χ p ∘ resolutionCylinder t) b :=
        (H.chart_cont p hp).continuousAt.comp
          ((resolutionCylinder_embeddingOn ht).immersionAt b trivial).smoothAt.continuousAt
      have hInv : ContinuousAt inv (C.cylinderMap p b) := hi.inverseSmoothAt.continuousAt
      have hInv' : Tendsto inv (𝓝 (C.cylinderMap p b)) (𝓝 b) := by
        unfold ContinuousAt at hInv
        rwa [hi.leftInverse_apply] at hInv
      have hnear : g =ᶠ[𝓝 (C.cylinderMap p b)] (χ p ∘ resolutionCylinder t) ∘ inv := by
        filter_upwards [hInv'.eventually ((openStrip_open r).eventually_mem
          (show b ∈ openStrip r from hb.trans_lt htr)),hi.rightInverseNear] with y hy hiy
        change g y = χ p (resolutionCylinder t (inv y))
        change C.cylinderMap p (inv y) = y at hiy
        exact (congrArg g hiy).symm.trans (hstrip p hp (inv y) (show |(inv y).2| ≤ r from hy.le))
      have hh := (hbc.tendsto.comp hInv').congr' hnear.symm
      have he : g (C.cylinderMap p b) = (χ p ∘ resolutionCylinder t) b :=
        hstrip p hp b (hmono hb)
      unfold ContinuousAt
      rw [he]
      exact hh
    · exact H.f_cont.continuousAt.congr (hoff x hx).symm
  refine ⟨t,g,d,ht,htr,(hcont.isClosedEmbedding hinj).isEmbedding,
    fun _ _ => rfl,hstrip,hoff,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    let : CompactSpace closedUnitDisk := isCompact_iff_compactSpace.mp isCompact_closedUnitDisk
    have hc : Continuous (fun z : closedUnitDisk => d p z.1) :=
      ((H.chart_cont p hp).comp (continuous_iff_continuousAt.mpr fun x =>
        (smoothAt_capParam t x).continuousAt)).comp continuous_subtype_val
    have hi : Injective (fun z : closedUnitDisk => d p z.1) := by
      intro z w he
      exact Subtype.ext ((swarm_local_resolved_cap (χ p) ht htr.le
        (H.chart_inj p hp)).2.1 z.2 w.2 he)
    exact (hc.isClosedEmbedding hi).isEmbedding
  · intro p hp q hq hne
    have hs (a : ScaledDisk) : d a '' closedUnitDisk ⊆ χ a '' Metric.closedBall 0 (r+r) := by
      rintro x ⟨z,hz,he⟩
      exact ⟨capParam t z,hcap z hz,he⟩
    exact (H.chart_pair hp hq hne).mono (hs p) (hs q)
  · intro p hp x z hz he
    obtain ⟨b,rfl,hb⟩ := hpre p hp x (capParam t z)
      ((norm_capParam_le ht hz).trans (by linarith)) he
    obtain ⟨hs,hz'⟩ := on_circle_of_resolutionCylinder_eq_capParam ht hb
    refine ⟨b.1,?_,hz'⟩
    rcases b with ⟨u,s⟩
    change s = 0 at hs
    subst s
    exact C.cylinderMap_zero p u
  · intro p hp
    rintro _ ⟨z,hz,rfl⟩
    exact H.chart_room p hp ⟨_,hcap z hz,rfl⟩
  · rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ R
    · obtain ⟨p,hp,b,hb,rfl⟩ := mem_iUnion₂.mp hx
      right
      rw [hstrip p hp b (hmono hb)]
      exact H.chart_room p hp ⟨_,hball b (hmono hb),rfl⟩
    · left
      rw [(hoff x hx).eq_of_nhds]
      exact mem_range_self _
  · have hInside (x : C.ambientSurface) (hx : x ∈ R) : g x ∈ U ∧ f x ∈ U := by
      obtain ⟨p,hp,b,hb,rfl⟩ := mem_iUnion₂.mp hx
      have hnorm : ‖resolutionCylinder 0 b‖ ≤ r+r := by
        simp only [resolutionCylinder, smoothedAbs_zero, Prod.norm_def, norm_smul,
          Real.norm_eq_abs, abs_abs, unitSphere.unit, mul_one, max_self]
        linarith [show |b.2| ≤ t from hb, H.radius_pos]
      constructor
      · rw [hstrip p hp b (hmono hb)]
        exact H.chart_room p hp ⟨_,hball b (hmono hb),rfl⟩
      · rw [H.cone p hp b (hmono hb)]
        exact H.chart_room p hp ⟨_,mem_closedBall_zero_iff.mpr hnorm,rfl⟩
    ext y
    constructor
    · rintro ⟨⟨x,rfl⟩,hy⟩
      have hx : x ∉ R := fun h => hy (hInside x h).1
      exact ⟨⟨x,(hoff x hx).eq_of_nhds.symm⟩,hy⟩
    · rintro ⟨⟨x,rfl⟩,hy⟩
      have hx : x ∉ R := fun h => hy (hInside x h).2
      exact ⟨⟨x,(hoff x hx).eq_of_nhds⟩,hy⟩

end SwarmLevel4SlitCharts

/-- The normal-plane transition is genuinely the differential of the
thickening in common collar coordinates: changing the normal frame on
the source multiplies that transition on the right by the rotation.
This is a normal (rank-two) transition, not a full ambient four-frame loop.
No orientability or spin condition on the ambient chart target is used. -/
theorem swarm_level4_frameTransition_mul
    {X Y : Type} [TopologicalSpace X] [SmoothRetract X]
    [TopologicalSpace Y] [SmoothRetract Y]
    {j k : X × ℂ → Y} {f : X → Y} {x : X}
    (hj : ThickeningAt j f x) (hk : ThickeningAt k f x)
    (h : X → unitCircle) :
    frameTransition (changeNormalFrame j (planeRotation ∘ h)) k x =
      frameTransition j k x ∘L planeRotation (h x) := by
  rw [← hj.frameTransition_comp hk (changeNormalFrame j (planeRotation ∘ h)),
    hj.frameTransition_changeNormalFrame]
  rfl

/-- Cancel an actual orientable rank-two transition measured between two
thickenings of the SAME collar base (e.g. in relative local coordinates).
The transition formula is derived from the two normal differentials,
rather than postulated as a winding-number transformation.
On the selected handle the new transition contracts; near every other
generator and the base chart the entire product framing germ is unchanged.
This does not identify the child's normal plane with the parent's normal
plane when the outlet changes the child's tangent plane. -/
theorem swarm_level4_cancel_actual_transition
    {Y : Type} [TopologicalSpace Y] [SmoothRetract Y]
    (C : HandleSites) (p : ScaledDisk) (hp : p ∈ C.sites)
    (j k : C.ambientSurface × ℂ → Y) (f : C.ambientSurface → Y)
    (hj : ∀ x, ThickeningAt j f x) (hk : ∀ x, ThickeningAt k f x)
    (hpos : ∀ u, detSign (frameTransition j k (C.generatingCircle p .second u)) = 1) :
    ∃ h : C.ambientSurface → unitCircle,
      (∀ x, SmoothAt h x) ∧
      (∀ x, ThickeningAt (changeNormalFrame j (planeRotation ∘ h)) f x) ∧
      HomotopicOn
        (fun u => frameTransition (changeNormalFrame j (planeRotation ∘ h)) k
          (C.generatingCircle p .second u))
        (fun _ => 1) univ (isomorphismLocus ℂ ℂ) ∧
      (∀ x v, x ∈ C.sphereChartSource →
        changeNormalFrame j (planeRotation ∘ h) =ᶠ[𝓝 (C.sphereInclusion x,v)] j) ∧
      (∀ q ∈ C.sites, ∀ a : TorusFactor, (p ≠ q ∨ TorusFactor.second ≠ a) →
        ∀ x v, changeNormalFrame j (planeRotation ∘ h) =ᶠ[𝓝 (C.generatingCircle q a x,v)] j) := by
  let A := fun u : unitCircle => frameTransition j k (C.generatingCircle p .second u)
  have hA : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact ((hj _).frameTransition_smoothAt (hk _)).continuousAt.comp
      (((C.generatingCircle_embeddingOn hp .second).immersionAt u trivial).smoothAt.continuousAt)
  obtain ⟨h,hs,hnull,hbase,hother⟩ :=
    swarm_level4_secondGauge_cancels_frame C p hp A hA
      (fun u => (hj _).invert (hk _)) hpos
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun x => (hs x).continuousAt
  have he : changeNormalFrame j (planeRotation ∘ h) = j ∘ swarmNormalGauge h hh := rfl
  refine ⟨h,hs,fun x => (hj x).tilt ((hs x).thenComp (planeRotation_smoothAt _))
    (planeRotation_invertible _),?_,?_,?_⟩
  · convert hnull using 1
    funext u
    exact swarm_level4_frameTransition_mul (hj _) (hk _) h
  · intro x v hx
    rw [he]; exact swarmNormalGauge_agreesNear h hh j _ v (hbase x hx)
  · intro q hq a ha x v
    rw [he]; exact swarmNormalGauge_agreesNear h hh j _ v (hother q hq a ha x)



/-- Relative normal transition in manifold collar coordinates. The ambient
target M needs no smooth-retract structure or parallelization: only the
two observed collar thickenings in a common coordinate map enter the
differential. The hypotheses are restricted to the selected circle.
All unchanged framing germs refer to the actual M-valued maps.
The required identification of an actual child outlet's normal plane
with this common collar normal plane remains separate. -/
theorem swarm_level4_cancel_manifold_collar_transition
    {M Y : Type} [TopologicalSpace Y] [SmoothRetract Y]
    (C : HandleSites) (p : ScaledDisk) (hp : p ∈ C.sites)
    (j k : C.ambientSurface × ℂ → M) (χ : M → Y) (f : C.ambientSurface → Y)
    (hj : ∀ u, ThickeningAt (χ ∘ j) f (C.generatingCircle p .second u))
    (hk : ∀ u, ThickeningAt (χ ∘ k) f (C.generatingCircle p .second u))
    (hpos : ∀ u, detSign (frameTransition (χ ∘ j) (χ ∘ k)
      (C.generatingCircle p .second u)) = 1) :
    ∃ h : C.ambientSurface → unitCircle, (∀ x, SmoothAt h x) ∧
      (∀ u, ThickeningAt (χ ∘ changeNormalFrame j (planeRotation ∘ h)) f
        (C.generatingCircle p .second u)) ∧
      HomotopicOn
        (fun u => frameTransition (χ ∘ changeNormalFrame j (planeRotation ∘ h))
          (χ ∘ k) (C.generatingCircle p .second u))
        (fun _ => 1) univ (isomorphismLocus ℂ ℂ) ∧
      (∀ x, changeNormalFrame j (planeRotation ∘ h) (x,0) = j (x,0)) ∧
      (∀ S : Set C.ambientSurface, ∀ ρ : ℝ,
        changeNormalFrame j (planeRotation ∘ h) '' (S ×ˢ Metric.closedBall 0 ρ) =
          j '' (S ×ˢ Metric.closedBall 0 ρ)) ∧
      (∀ x v, x ∈ C.sphereChartSource →
        changeNormalFrame j (planeRotation ∘ h) =ᶠ[𝓝 (C.sphereInclusion x,v)] j) ∧
      (∀ q ∈ C.sites, ∀ a : TorusFactor, (p ≠ q ∨ TorusFactor.second ≠ a) →
        ∀ x v, changeNormalFrame j (planeRotation ∘ h) =ᶠ[𝓝 (C.generatingCircle q a x,v)] j) := by
  let A := fun u : unitCircle => frameTransition (χ ∘ j) (χ ∘ k)
    (C.generatingCircle p .second u)
  have hA : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact ((hj u).frameTransition_smoothAt (hk u)).continuousAt.comp
      (((C.generatingCircle_embeddingOn hp .second).immersionAt u trivial).smoothAt.continuousAt)
  obtain ⟨h,hs,hnull,hbase,hother⟩ :=
    swarm_level4_secondGauge_cancels_frame C p hp A hA
      (fun u => (hj u).invert (hk u)) hpos
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun x => (hs x).continuousAt
  have he : changeNormalFrame j (planeRotation ∘ h) = j ∘ swarmNormalGauge h hh := rfl
  have hc : χ ∘ changeNormalFrame j (planeRotation ∘ h) =
      changeNormalFrame (χ ∘ j) (planeRotation ∘ h) := rfl
  refine ⟨h,hs,?_,?_,fun x => changeNormalFrame_zero _ x,?_,?_,?_⟩
  · rw [hc]
    exact fun u => (hj u).tilt ((hs _).thenComp (planeRotation_smoothAt _))
      (planeRotation_invertible _)
  · rw [hc]
    convert hnull using 1
    funext u
    exact swarm_level4_frameTransition_mul (hj u) (hk u) h
  · intro S ρ
    rw [he]
    exact swarmNormalGauge_carrier h hh j S ρ
  · intro x v hx
    rw [he]; exact swarmNormalGauge_agreesNear h hh j _ v (hbase x hx)
  · intro q hq a ha x v
    rw [he]; exact swarmNormalGauge_agreesNear h hh j _ v (hother q hq a ha x)

/-- If a full attached four-frame is compared with a reference full frame
by a block normal transition, a contraction of the rank-two transition
also contracts the full frame relative to the reference. This gives the
precise implication to OAI's HasNullFrameLoop in model coordinates.
It is not the converse (the latter only sees the ambient loop). -/
theorem swarm_level4_hasNullFrameLoop_of_blockTransition
    (f g : ambientSelfMap) (hg : HasNullFrameLoop g)
    (A : unitCircle → ℂ →L[ℝ] ℂ)
    (hA : HomotopicOn A (fun _ => 1) univ (isomorphismLocus ℂ ℂ))
    (he : ∀ u, differential f (circleInPlane u) =
      differential g (circleInPlane u) ∘L ((1 : ℂ →L[ℝ] ℂ).prodMap (A u))) :
    HasNullFrameLoop f := by
  unfold HasNullFrameLoop at hg ⊢
  have h1 : HomotopicOn (fun _ : unitCircle => (1 : ℂ →L[ℝ] ℂ)) (fun _ => 1)
      univ (isomorphismLocus ℂ ℂ) :=
    HomotopicOn.refl continuousOn_const (fun _ _ => iso_one ℂ)
  have hb := h1.prodMapLinearMap hA
  have hg' : HomotopicOn (differential g ∘ circleInPlane) (differential g ∘ circleInPlane)
      univ (isomorphismLocus complexTwoSpace complexTwoSpace) :=
    HomotopicOn.refl hg.cont hg.maps
  have ht := hg'.composeLinearMap hb
  obtain ⟨v,hv,hh⟩ := hg
  refine ⟨v,hv,?_⟩
  apply (ht.congrNear (fun u _ => he u) (fun u _ => ?_)).trans hh
  apply ContinuousLinearMap.ext
  intro x
  rfl

section V3Dual

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

/-- No self-double point of the actual V3 dual lies on the stage-one
core, independently of the signs and even without a finiteness hypothesis. -/
theorem swarm_level4_dual_double_avoids_root
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {u v : SphereS2} (hne : u ≠ v) (he : (Q.dual k).core u = (Q.dual k).core v) :
    (Q.dual k).core u ∉ (G_W k).stage1.toThickened.coreSurface := by
  intro hx
  exact hne ((Q.hit_preimage_unique k u hx).trans (Q.hit_preimage_unique k v (he ▸ hx)).symm)

/-- The cap-frame family is locally finite for the actual repaired V2 input,
even before full-frame thinning. -/
theorem swarm_level4_v2_capFrame_locallyFinite
    (E : V3BalancedCoreCaps_v2 Q N_sep) :
    LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) =>
      range (E.cap j.1 j.2).disc.framing) := by
  intro x
  obtain ⟨V,hV,hF⟩ := E.N_sep_lf x
  refine ⟨V,hV,?_⟩
  have hP : (Sigma.fst : (Σ k, Height2CapIndex (G_W k)) → OG.κ) ⁻¹'
      {k | (N_sep k ∩ V).Nonempty} |>.Finite := by
    apply hF.preimage'
    intro k _
    apply ((finite_univ : (univ : Set (Height2CapIndex (G_W k))).Finite).image
      (Sigma.mk k)).subset
    rintro ⟨l,i⟩ hl
    change l = k at hl
    subst l
    exact ⟨i,trivial,rfl⟩
  apply hP.subset
  rintro ⟨k,i⟩ ⟨y,hy,hyV⟩
  exact ⟨y,E.cap_sub k i hy,hyV⟩

/-- All double points of Q.dual have an arbitrarily restricted common
open surgery room avoiding the root core, extended obstacle and every
separated V2 cap frame. This uses the exact V2 local finiteness and
the uniqueness of the root preimage; no assumption on separation of duals
with different k is made. -/
theorem swarm_level4_dual_surgeryRoom
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ)
    {U : Set M} (hU : IsOpen U) (hDU : range (Q.dual k).core ⊆ U) :
    ∃ V : Set M, IsOpen V ∧ V ⊆ U ∩ interior (N₀ k) ∧
      Disjoint V (G_W k).stage1.toThickened.coreSurface ∧
      Disjoint V OG.obstacleWExt ∧
      (∀ l i, Disjoint V (range (E.cap l i).disc.framing)) ∧
      (∀ u v : SphereS2, u ≠ v → (Q.dual k).core u = (Q.dual k).core v →
        (Q.dual k).core u ∈ V) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F := ⋃ j : Σ k, Height2CapIndex (G_W k), range (E.cap j.1 j.2).disc.framing
  have hF : IsClosed F :=
    (swarm_level4_v2_capFrame_locallyFinite E).isClosed_iUnion
      (fun j => (isCompact_range (E.cap j.1 j.2).disc.framing.continuous).isClosed)
  let B := (G_W k).stage1.toThickened.coreSurface
  let V := ((U ∩ interior (N₀ k)) ∩ OG.obstacleWExtᶜ) \ (B ∪ F)
  refine ⟨V, ((hU.inter isOpen_interior).inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff
      ((G_W k).stage1.toThickened.isCompact_coreSurface.isClosed.union hF),
    fun _ hx => hx.1.1,
    disjoint_left.mpr (fun x hx hy => hx.2 (Or.inl hy)),
    disjoint_left.mpr (fun x hx hy => hx.1.2 hy),
    fun l i => disjoint_left.mpr (fun x hx hy => hx.2 (Or.inr (mem_iUnion.mpr ⟨⟨l,i⟩,hy⟩))),
    ?_⟩
  intro u v hne he
  have hc : (Q.dual k).core u ∈ range (Q.dual k).core := mem_range_self u
  have hf := (Q.dual k).range_core_subset hc
  refine ⟨⟨⟨hDU hc,Q.dual_sub k hf⟩,fun h => disjoint_left.mp (Q.dual k).disjoint_K hf h⟩,?_⟩
  rintro (h | h)
  · exact swarm_level4_dual_double_avoids_root Q k hne he h
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (E.cap_dual j.1 j.2 k) hj hf

/-- Any carrier edit supported in the root-disjoint surgery room retains
the exact original singleton intersection with Stage 1. -/
theorem swarm_level4_dual_preserves_hit
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {T V : Set M} (hV : Disjoint V (G_W k).stage1.toThickened.coreSurface)
    (heq : T \ V = range (Q.dual k).core \ V) :
    T ∩ (G_W k).stage1.toThickened.coreSurface = {(Q.dual k).core (Q.hitSphere k)} := by
  rw [← Q.hit_unique k]
  ext x
  constructor <;> intro hx
  · have hn : x ∉ V := fun h => disjoint_left.mp hV h hx.2
    have h : x ∈ range (Q.dual k).core \ V := heq ▸ ⟨hx.1,hn⟩
    exact ⟨h.1,hx.2⟩
  · have hn : x ∉ V := fun h => disjoint_left.mp hV h hx.2
    have h : x ∈ T \ V := heq.symm ▸ ⟨hx.1,hn⟩
    exact ⟨h.1,hx.2⟩

/-- A concrete regular punctured-dual framed disk, with its full original
dual support retained. It already avoids every separated V2 cap, the
extended obstacle, and the stage-one core. Its boundary is the exact
latitude in the root product patch. No claim of balance or a particular
Level-3 outlet boundary is made for this disk. -/
theorem swarm_level4_exists_puncturedDual
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ) :
    ∃ (R : ℝ) (hR : 0 < R)
      (b : FramedDiskBoundary M OG.obstacleWExt) (C : SmoothCap4D b),
      C.disc.extMap = puncturedSphereFramedMap4D (Q.dual k) (Q.hitSphere k) R ∧
      (∀ p : StandardHandle, C.disc.framing p =
        (Q.dual k).framing (puncturedSphereCap (Q.hitSphere k) hR p.1,p.2)) ∧
      (∀ p : attachingRegion, b.map p =
        (Q.dual k).framing (v3LatitudePlus (Q.hitSphere k) (R • p.1.1.1),p.1.2)) ∧
      range C.disc.framing ⊆ range (Q.dual k).framing ∧
      range C.disc.framing ⊆ interior (N₀ k) ∧
      Disjoint (range C.disc.framing) OG.obstacleWExt ∧
      Disjoint (range C.disc.framing) (G_W k).stage1.toThickened.coreSurface ∧
      (∀ l i, Disjoint (range C.disc.framing) (range (E.cap l i).disc.framing)) := by
  obtain ⟨R,hR,b,C,_,hExt,hFrame,hBdy,_,hSub,hObs,hRoot,_,_,_,_,_⟩ :=
    Q.exists_regularLatitudeCap k
  have hD : range C.disc.framing ⊆ range (Q.dual k).framing := by
    rintro _ ⟨p,rfl⟩
    exact ⟨(puncturedSphereCap (Q.hitSphere k) hR p.1,p.2),(hFrame p).symm⟩
  exact ⟨R,hR,b,C,hExt,hFrame,hBdy,hD,hSub,hObs,hRoot,
    fun l i => (E.cap_dual l i k).symm.mono_left hD⟩

end V3Dual

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarm_level4_local_resolution_family
#print axioms Poincare4DModern.Core.swarm_level4_frameTransition_mul
#print axioms Poincare4DModern.Core.swarm_level4_cancel_actual_transition

#print axioms Poincare4DModern.Core.swarm_level4_dual_double_avoids_root
#print axioms Poincare4DModern.Core.swarm_level4_v2_capFrame_locallyFinite
#print axioms Poincare4DModern.Core.swarm_level4_dual_surgeryRoom
#print axioms Poincare4DModern.Core.swarm_level4_dual_preserves_hit
#print axioms Poincare4DModern.Core.swarm_level4_exists_puncturedDual

#print axioms Poincare4DModern.Core.SwarmLevel4SlitCharts.exists_small_scale
#print axioms Poincare4DModern.Core.SwarmLevel4SlitCharts.exists_embedded_resolution

#print axioms Poincare4DModern.Core.swarm_level4_cancel_manifold_collar_transition
#print axioms Poincare4DModern.Core.swarm_level4_hasNullFrameLoop_of_blockTransition
