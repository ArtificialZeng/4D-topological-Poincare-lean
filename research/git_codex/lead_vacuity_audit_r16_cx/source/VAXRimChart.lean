import VAXRimResident
import GPLRow3FaceClip
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.VAX
open Set Metric Topology
open Thm51Rows34 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open GlobalSelfPlumbing (normalRadius portRadius LocalPatch)
open ThreeStageMeridian (faceRadius)
open CassonDesignRealization.ArbitraryTree (nodeBlock isClosedEmbedding_nodeBlock)
open DifferentialGeometry.Topology

private theorem resident_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsEmbedding f) {x : A} {V : Set A} (hV : IsOpen V) (hx : x ∈ V)
    (h : f x ∈ interior (range f)) : f x ∈ interior (f '' V) := by
  obtain ⟨U,hU,hUV⟩ := hf.isInducing.isOpen_iff.mp hV
  have hxU : f x ∈ U := by
    change x ∈ f ⁻¹' U
    rwa [hUV]
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Filter.inter_mem (hU.mem_nhds hxU) (isOpen_interior.mem_nhds h)) ?_)
  rintro y ⟨hyU,hy⟩
  obtain ⟨p,rfl⟩ := interior_subset hy
  exact ⟨p,by rw [← hUV]; exact hyU,rfl⟩

private theorem no_chart_at_disk_rim {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {f : A → X} (hf : IsEmbedding f) {q : A} {F : Set A}
    (hq : f q ∈ interior (f '' F)) (k : A → ℂ × ℂ) (hk : Continuous k)
    (hki : Function.Injective k)
    (hF : ∀ z ∈ F, ‖(k z).1‖ ≤ normalRadius)
    (hu : ‖(k q).1‖ = normalRadius)
    (c : OpenPartialHomeomorph (ℂ × ℂ) X) : f q ∉ c.target := by
  classical
  intro hc
  let V := interior (f '' F)
  let U := c.source ∩ c ⁻¹' V
  have hU : IsOpen U := c.isOpen_inter_preimage isOpen_interior
  let e := hf.toHomeomorph
  let v : U := ⟨c.symm (f q), c.map_target hc, by
    change c (c.symm (f q)) ∈ V
    rw [c.right_inv hc]
    exact hq⟩
  let r (y : U) : range f :=
    ⟨c y.val, image_subset_range _ _ (interior_subset y.property.2)⟩
  have hr : Continuous r := ((c.continuousOn.mono inter_subset_left).domRestrict).subtype_mk _
  let g (y : U) := k (e.symm (r y))
  have hg : Continuous g := hk.comp (e.symm.continuous.comp hr)
  have hgi : Function.Injective g := by
    intro x y h
    have hxy : r x = r y := e.symm.injective (hki h)
    exact Subtype.ext (c.injOn x.property.1 y.property.1 (congrArg Subtype.val hxy))
  let G (y : ℂ × ℂ) : ℂ × ℂ := if h : y ∈ U then g ⟨y,h⟩ else 0
  have hread (y : U) : G y.val = g y := by simp [G,y.property]
  have hGc : ContinuousOn G U := continuousOn_iff_continuous_domRestrict.mpr
    (hg.congr fun y => (hread y).symm)
  have hGi : InjOn G U := by
    intro x hx y hy h
    exact congrArg Subtype.val (hgi ((hread ⟨x,hx⟩).symm.trans (h.trans (hread ⟨y,hy⟩))))
  have hOpen : IsOpen (G '' U) := invariance_of_domain_isOpen_image_of_finrank_eq rfl hU hGc hGi
  have hqG : k q ∈ G '' U := by
    refine ⟨v.val,v.property,?_⟩
    rw [hread v]
    change k (e.symm (r v)) = k q
    have hrv : r v = e q := Subtype.ext (c.right_inv hc)
    rw [hrv,e.symm_apply_apply]
  have hnorm : ∀ y ∈ G '' U, ‖y.1‖ ≤ normalRadius := by
    rintro _ ⟨y,hy,rfl⟩
    rw [hread ⟨y,hy⟩]
    obtain ⟨z,hz,heq⟩ := interior_subset hy.2
    have hzy : e z = r ⟨y,hy⟩ := Subtype.ext heq
    change ‖(k (e.symm (r ⟨y,hy⟩))).1‖ ≤ normalRadius
    rw [← hzy,e.symm_apply_apply]
    exact hF z hz
  let ray : ℝ → ℂ × ℂ := fun t => (t • (k q).1,(k q).2)
  have hRay : Continuous ray := (continuous_id.smul continuous_const).prodMk continuous_const
  have h1 : ray 1 = k q := by simp [ray]
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (hOpen.preimage hRay) 1
    (show ray 1 ∈ G '' U from h1.symm ▸ hqG)
  let t : ℝ := 1 + ε / 2
  have ht : 1 < t := by dsimp [t]; linarith
  have hball : t ∈ ball (1 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, show t - 1 = ε / 2 by dsimp [t]; ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hnormt := hnorm (ray t) (hsub hball)
  change ‖t • (k q).1‖ ≤ normalRadius at hnormt
  rw [norm_smul, Real.norm_of_nonneg (by linarith), hu] at hnormt
  have hpos : 0 < normalRadius := by norm_num [normalRadius]
  nlinarith

/-- A literal signed torus at any port has a rim point outside every open
four-dimensional Euclidean chart of the full original handle. -/
theorem torus_has_no_chart_at_rim (Q : LevelTree) (d : ℕ) (a : PortIndex Q d) :
    ∃ p : S1 × S1, ∀ c : OpenPartialHomeomorph (ℂ × ℂ) (Handle Q),
      nodeBlock Q d a.1
        (FiniteKinkPlumbing.localInclusion (Q.sign d a.1) a.2
          (torusPatch (Q.sign d a.1 a.2) p)) ∉ c.target := by
  let s := Q.sign d a.1
  let l := FiniteKinkPlumbing.localInclusion s a.2
  let b := nodeBlock Q d a.1
  let w : S1 := one
  obtain ⟨u,hout⟩ := row3Rim_exists_misses_attach s a.2 w
  let p := torusPatch (s a.2) (u,w)
  have hoff := row3Rim_not_blockOutside s a.2 u w
  have hin : l p ∉ range (FiniteCorrectedOuterMark.correctedMark s) := by
    rw [FiniteCorrectedOuterMark.range_correctedMark]
    rintro ⟨x,hx⟩
    exact hoff ⟨_,hx⟩
  have hl := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion s a.2).isEmbedding
  have hb := (isClosedEmbedding_nodeBlock Q d a.1).isEmbedding
  have hlocal := row3LocalPatch_resident s a.2 p hoff
  have hpatch := resident_image hl (row3FaceBand_open _) (row3Rim_in_faceBand _ u w) hlocal
  have hblock := resident_nodeBlock (Q := Q) (d := d) (v := a.1) (l p) hin hout
  have hresident := resident_image (f := b) (V := interior (l '' row3FaceBand (s a.2)))
    hb isOpen_interior hpatch hblock
  have hF : (b ∘ l) p ∈ interior ((b ∘ l) '' row3FaceBand (s a.2)) := by
    refine interior_mono ?_ hresident
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := interior_subset hy
    exact ⟨z,hz,rfl⟩
  let e := KinkyPlumbing.closedPlumbingHomeomorph (s a.2) (by norm_num : normalRadius ≤ portRadius)
  let k (z : LocalPatch (s a.2)) : ℂ × ℂ := (e z).val
  have hk : Continuous k := continuous_subtype_val.comp e.continuous
  have hki : Function.Injective k := Subtype.val_injective.comp e.injective
  have hbound (z : LocalPatch (s a.2)) (hz : z ∈ row3FaceBand (s a.2)) :
      ‖(k z).1‖ ≤ normalRadius := by
    change 0 < ‖(k z).1‖ ∧ normalRadius < ‖(k z).2‖ ∧ ‖(k z).2‖ < portRadius at hz
    rcases (e z).property with h | h
    · exact (not_le_of_gt hz.2.1 h.2).elim
    · exact h.1
  have hq : ‖(k p).1‖ = normalRadius := by
    change ‖(KinkyPlumbing.closedRealization (s a.2) _ (torusPatch (s a.2) (u,w))).1‖ = _
    rw [torusPatch_realization]
    change ‖normalRadius • (u : ℂ)‖ = _
    rw [norm_smul, mem_sphere_zero_iff_norm.mp u.property, mul_one, Real.norm_of_nonneg]
    norm_num [normalRadius]
  exact ⟨(u,w), no_chart_at_disk_rim (hb.comp hl) hF k hk hki hbound hq⟩

end Poincare4D.VAX
