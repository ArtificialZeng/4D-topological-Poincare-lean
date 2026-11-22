import VAANodeBlockResident
import R4DStatements
import GPLRow3FaceRim
import GPLRow3FaceClip
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

/-!
# VAA Collars: Emptiness of `ImmersedCleanCollar`, `PortCollar`, and `CollarChain`

Proves that at ANY depth `m`, for any `a : PortIndex Q m`, no `OrientedCharts FourSpace (Handle Q)`
can contain the full image of `distinguishedTorus Q m m le_rfl a.1 a.2` inside `charts.regular`.

Immediate consequences for frozen Row 4 collar structures (at `m = 3`):
- `IsEmpty (R2.ImmersedCleanCollar S I)` whenever `LowNonterminal Q 3`;
- `IsEmpty (Row4Design.PortCollar S' I' Q p)` whenever `LowNonterminal Q 3`;
- `IsEmpty (Row4Design.CollarChain G w)` for every `Q`, `G : GeometricTower Q 3`, `w : ℕ`;
- Frozen `Row4Design.collarChainStepTarget` and `Row4Design.triangularStageTarget` hold VACUOUSLY.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.VAA

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex)
open PlacementContractR3 (Handle SmoothStage GeometricTower)
open Thm51Rows34 (S1 one LowNonterminal torusPatch distinguishedTorus InternalTower
  torusPatch_realization row3Rim_not_blockOutside row3Rim_exists_misses_attach
  row3LocalPatch_resident row3FaceBand row3FaceBand_open row3Rim_in_faceBand)
open Thm51Rows34.R2 (FourSpace OrientedCharts ImmersedCleanCollar)
open Row4Design (PortCollar CollarChain)
open GlobalSelfPlumbing (normalRadius portRadius)
open ThreeStageMeridian (faceRadius)
open DifferentialGeometry.Topology (invariance_of_domain_isOpen_image_of_finrank_eq)
open CassonDesignRealization.ArbitraryTree (nodeBlock isClosedEmbedding_nodeBlock)

private theorem resident_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsEmbedding f) {x : A} {V : Set A} (hV : IsOpen V) (hx : x ∈ V)
    (h : f x ∈ interior (range f)) : f x ∈ interior (f '' V) := by
  obtain ⟨U, hU, hUV⟩ := hf.isInducing.isOpen_iff.mp hV
  have hxU : f x ∈ U := by change x ∈ f ⁻¹' U; rwa [hUV]
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Filter.inter_mem (hU.mem_nhds hxU) (isOpen_interior.mem_nhds h)) ?_)
  rintro y ⟨hyU, hy⟩
  obtain ⟨p, rfl⟩ := interior_subset hy
  exact ⟨p, by rwa [← hUV], rfl⟩

/-- No `OrientedCharts FourSpace (Handle Q)` can cover the full depth-`m` distinguished torus
of any port `a : PortIndex Q m`. -/
theorem not_torus_subset_charts_regular (Q : LevelTree) (m : ℕ) (a : PortIndex Q m)
    (charts : OrientedCharts FourSpace (Handle Q)) :
    ¬ ∀ p : S1 × S1, (distinguishedTorus Q m m le_rfl a.1 a.2 p).val ∈ charts.regular := by
  intro hreg
  let w : S1 := one
  obtain ⟨u, hout⟩ := row3Rim_exists_misses_attach (Q.sign m a.1) a.2 w
  let neg := Q.sign m a.1 a.2
  let l := FiniteKinkPlumbing.localInclusion (Q.sign m a.1) a.2
  let p := torusPatch neg (u, w)
  have hoff : l p ∉ range (FiniteKinkPlumbing.outsideInclusion (Q.sign m a.1)) :=
    row3Rim_not_blockOutside (Q.sign m a.1) a.2 u w
  have hin : l p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign m a.1)) := by
    rw [FiniteCorrectedOuterMark.range_correctedMark]
    rintro ⟨x, hx⟩
    exact hoff ⟨_, hx⟩
  have hres_blk : nodeBlock Q m a.1 (l p) ∈ interior (range (nodeBlock Q m a.1)) :=
    nodeBlock_resident Q m a.1 (l p) hin hout
  have hres_loc : l p ∈ interior (l '' row3FaceBand neg) :=
    resident_image (FiniteKinkPlumbing.isClosedEmbedding_localInclusion (Q.sign m a.1) a.2).isEmbedding
      (row3FaceBand_open neg) (row3Rim_in_faceBand neg u w) (row3LocalPatch_resident _ a.2 p hoff)
  have hres_band : nodeBlock Q m a.1 (l p) ∈
      interior (nodeBlock Q m a.1 '' (l '' row3FaceBand neg)) := by
    have h1 := resident_image (isClosedEmbedding_nodeBlock Q m a.1).isEmbedding
      isOpen_interior hres_loc hres_blk
    exact interior_mono (image_mono interior_subset) h1
  let f : GlobalSelfPlumbing.LocalPatch neg → Handle Q := fun r => nodeBlock Q m a.1 (l r)
  have hf_emb : IsEmbedding f :=
    (isClosedEmbedding_nodeBlock Q m a.1).isEmbedding.comp
      (FiniteKinkPlumbing.isClosedEmbedding_localInclusion (Q.sign m a.1) a.2).isEmbedding
  have hxreg : f p ∈ charts.regular := hreg (u, w)
  let c := charts.chart (f p)
  have hxc : f p ∈ c.source := charts.mem_source (f p) hxreg
  let V : Set (Handle Q) := interior (f '' row3FaceBand neg)
  have hfxV : f p ∈ V := by simpa [V, f, image_image] using hres_band
  let U : Set FourSpace := c.target ∩ c.symm ⁻¹' V
  have hU : IsOpen U := c.isOpen_inter_preimage_symm isOpen_interior
  let q₀ : FourSpace := c (f p)
  have hq₀ : q₀ ∈ U := ⟨c.map_source hxc, by
    change c.symm (c (f p)) ∈ V
    rw [c.left_inv hxc]
    exact hfxV⟩
  let emb := hf_emb.toHomeomorph
  let e := KinkyPlumbing.closedPlumbingHomeomorph neg (by norm_num : normalRadius ≤ portRadius)
  have hVsub : V ⊆ range f := interior_subset.trans (image_subset_range f _)
  let g : U → FourSpace := fun z => (e (emb.symm ⟨c.symm z.val, hVsub z.property.2⟩)).val
  have hg_cont : Continuous g := by
    have hc' : Continuous (fun z : U => c.symm z.val) :=
      (c.continuousOn_symm.mono inter_subset_left).domRestrict
    exact continuous_subtype_val.comp (e.continuous.comp (emb.symm.continuous.comp (hc'.subtype_mk _)))
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have h1 : emb.symm ⟨c.symm x.val, hVsub x.property.2⟩ =
        emb.symm ⟨c.symm y.val, hVsub y.property.2⟩ := e.injective (Subtype.ext hxy)
    have h2 : c.symm x.val = c.symm y.val := congrArg Subtype.val (emb.symm.injective h1)
    exact Subtype.ext (c.symm.injOn x.property.1 y.property.1 h2)
  classical
  let g' : FourSpace → FourSpace := fun z => if h : z ∈ U then g ⟨z, h⟩ else 0
  have hgr (z : U) : g' z.val = g z := by simp [g', z.property]
  have hg' : ContinuousOn g' U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hg_cont.congr fun z => (hgr z).symm
  have hi : InjOn g' U := fun x hx y hy h =>
    congrArg Subtype.val (hg_inj ((hgr ⟨x, hx⟩).symm.trans (h.trans (hgr ⟨y, hy⟩))))
  have hopen : IsOpen (g' '' U) :=
    invariance_of_domain_isOpen_image_of_finrank_eq rfl hU hg' hi
  have hp_img : (e p).val ∈ g' '' U := by
    refine ⟨q₀, hq₀, ?_⟩
    rw [hgr ⟨q₀, hq₀⟩]
    change (e (emb.symm ⟨c.symm (c (f p)), _⟩)).val = (e p).val
    have heq : (⟨c.symm (c (f p)), hVsub hq₀.2⟩ : range f) = emb p := Subtype.ext (c.left_inv hxc)
    rw [heq, emb.symm_apply_apply]
  have hp_real : (e p).val = (normalRadius • (u : ℂ), faceRadius • (w : ℂ)) :=
    torusPatch_realization neg (u, w)
  have hsub_disk : g' '' U ⊆ {z : FourSpace | ‖z.1‖ ≤ normalRadius} := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hgr ⟨z, hz⟩]
    obtain ⟨r, hr, hrf⟩ := interior_subset hz.2
    have hre : emb.symm ⟨c.symm z, hVsub hz.2⟩ = r := by
      have : (⟨c.symm z, hVsub hz.2⟩ : range f) = emb r := Subtype.ext hrf.symm
      rw [this, emb.symm_apply_apply]
    change ‖(e (emb.symm ⟨c.symm z, hVsub hz.2⟩)).val.1‖ ≤ normalRadius
    rw [hre]
    rcases (e r).property with h | h
    · exact (not_le_of_gt hr.2.1 h.2).elim
    · exact h.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (e p).val hp_img
  let z_out : FourSpace := ((normalRadius + δ / 2) • (u : ℂ), faceRadius • (w : ℂ))
  have hdist : dist z_out (e p).val < δ := by
    rw [hp_real, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    change ‖(normalRadius + δ / 2) • (u : ℂ) - normalRadius • (u : ℂ)‖ < δ
    rw [← sub_smul, add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.mp u.property,
      mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have hout_disk : ‖z_out.1‖ ≤ normalRadius := hsub_disk (hball hdist)
  change ‖(normalRadius + δ / 2) • (u : ℂ)‖ ≤ normalRadius at hout_disk
  rw [norm_smul, mem_sphere_zero_iff_norm.mp u.property, mul_one,
    Real.norm_of_nonneg (by linarith [show (0 : ℝ) < normalRadius by norm_num [normalRadius]])] at hout_disk
  linarith

private theorem portIndex_nonempty_of_lowNonterminal (Q : LevelTree) :
    ∀ (m : ℕ), LowNonterminal Q m → Nonempty (PortIndex Q m)
  | 0, hQ => ⟨⟨rootVertex Q, ⟨0, hQ 0 le_rfl (rootVertex Q)⟩⟩⟩
  | m + 1, hQ => by
    obtain ⟨a⟩ := portIndex_nonempty_of_lowNonterminal Q m (fun d hd => hQ d (by omega))
    let v : Vertex Q (m + 1) := (Q.children m).symm a
    exact ⟨⟨v, ⟨0, hQ (m + 1) le_rfl v⟩⟩⟩

/-- **EMPTY #1:** `ImmersedCleanCollar S I` is empty whenever `LowNonterminal Q 3` holds. -/
theorem immersedCleanCollar_isEmpty_of_lowNonterminal {Q T : LevelTree} (hQ : LowNonterminal Q 3)
    (S : SmoothStage Q 3) (I : InternalTower Q 3 T 3) :
    IsEmpty (ImmersedCleanCollar S I) := by
  constructor
  intro C
  obtain ⟨a⟩ := portIndex_nonempty_of_lowNonterminal Q 3 hQ
  refine not_torus_subset_charts_regular Q 3 a C.charts fun p => ?_
  have hr : p ∈ (C.torus_immersion a).source.regular := by
    rw [C.torus_regular a]; exact mem_univ _
  exact (C.torus_immersion a).image_regular p hr

/-- **EMPTY #2:** `PortCollar S' I' Q p` is empty whenever `LowNonterminal Q 3` holds. -/
theorem portCollar_isEmpty_of_lowNonterminal {Q' T' Q : LevelTree} (hQ : LowNonterminal Q 3)
    (S' : SmoothStage Q' 3) (I' : InternalTower Q' 3 T' 3) (p : PortIndex Q 3 → PortIndex Q' 3) :
    IsEmpty (PortCollar S' I' Q p) := by
  constructor
  intro C
  obtain ⟨a⟩ := portIndex_nonempty_of_lowNonterminal Q 3 hQ
  refine not_torus_subset_charts_regular Q' 3 (p a) C.charts fun q => ?_
  have hr : q ∈ (C.torus_immersion a).source.regular := by
    rw [C.torus_regular a]; exact mem_univ _
  exact (C.torus_immersion a).image_regular q hr

/-- **EMPTY #3:** `CollarChain G w` is empty for every `Q`, `G : GeometricTower Q 3`, `w : ℕ`. -/
theorem collarChain_isEmpty {Q : LevelTree} (G : GeometricTower Q 3) (w : ℕ) :
    IsEmpty (CollarChain G w) := by
  constructor
  intro C
  have hQ : LowNonterminal Q 3 := fun d hd v => G.nonterminal ⟨d, by omega⟩ v
  exact (immersedCleanCollar_isEmpty_of_lowNonterminal hQ G.smoothStage (C.stage 0).into).false C.first_collar

/-- Frozen B8 step (`Row4Design.collarChainStepTarget`) is VACUOUSLY TRUE. -/
theorem collarChainStepTarget_vacuous : Row4Design.collarChainStepTarget :=
  fun _ G _ w ⟨C⟩ => ((collarChain_isEmpty G w).false C).elim

/-- Frozen B9 (`Row4Design.triangularStageTarget`) is VACUOUSLY TRUE. -/
theorem triangularStageTarget_vacuous : Row4Design.triangularStageTarget :=
  fun Q _ _ G₃ C => ((collarChain_isEmpty G₃.tower (Row4Design.collarCount Q)).false C).elim

end Poincare4D.VAA
