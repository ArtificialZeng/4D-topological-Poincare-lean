import H6CModelLens
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric TopologicalSpace
namespace Poincare4D.Section10H6
open Section10Skeleton ProperCobordism RefGeometry

theorem referenceBase_interior (z : Base) : z ∈ interior ReferenceBase ↔ ‖z.1‖ < 2 ∧ ‖z.2‖ < 2 := by
  have hK : ReferenceBase = closedBall (0:E2) 2 ×ˢ closedBall (0:E2) 2 := by
    ext z; simp [ReferenceBase,Metric.mem_closedBall,dist_zero_right]
  rw [hK,interior_prod_eq,interior_closedBall (0:E2) (by norm_num : (2:ℝ) ≠ 0)]
  simp only [mem_prod,Metric.mem_ball,dist_zero_right]

theorem referenceHeight_zero_iff (z : ReferenceBase) : φstd z.val = 0 ↔ z.val ∉ interior ReferenceBase := by
  rw [referenceBase_interior]
  constructor
  · intro h ⟨ha,hb⟩
    have hp : 0 < min (2-‖z.val.1‖) (4-2*‖z.val.2‖) := lt_min (by linarith) (by linarith)
    have hm := lt_of_lt_of_le hp (le_max_right 0 (min (2-‖z.val.1‖) (4-2*‖z.val.2‖)))
    change 0 < φstd z.val at hm
    rw [h] at hm
    exact (lt_irrefl _ hm)
  · intro h
    by_contra hn
    exact h (φstd_support z.val hn)

variable {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P} {Z : RelTriad U}
variable (D : CancellingPresentation Z) (k : Fin D.three)

def referenceCoordinate (x : Z.lower) : Base := by
  classical
  exact if hx : x ∈ pairAttachingRegion D k then (attachingHomeomorph D k ⟨x,hx⟩).val else 0

theorem referenceCoordinate_on (x : pairAttachingRegion D k) :
    referenceCoordinate D k x.val = (attachingHomeomorph D k x).val := by
  unfold referenceCoordinate
  rw [dite_eq_left x.property]

theorem referenceCoordinate_continuousOn : ContinuousOn (referenceCoordinate D k) (pairAttachingRegion D k) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : pairAttachingRegion D k => referenceCoordinate D k x.val)
  have heq := funext (referenceCoordinate_on D k)
  rw [heq]
  exact continuous_subtype_val.comp (attachingHomeomorph D k).continuous

theorem referenceCoordinate_injOn : InjOn (referenceCoordinate D k) (pairAttachingRegion D k) := by
  intro x hx y hy h
  rw [referenceCoordinate_on D k ⟨x,hx⟩,referenceCoordinate_on D k ⟨y,hy⟩] at h
  exact congrArg Subtype.val ((attachingHomeomorph D k).injective (Subtype.ext h))

def referenceAttach (x₀ : Z.lower) (z : Base) : Z.lower := by
  classical
  exact if hz : z ∈ ReferenceBase then ((attachingHomeomorph D k).symm ⟨z,hz⟩).val else x₀

theorem referenceAttach_on (x₀ : Z.lower) (z : ReferenceBase) :
    referenceAttach D k x₀ z.val = ((attachingHomeomorph D k).symm z).val := by
  unfold referenceAttach
  rw [dite_eq_left z.property]

theorem referenceAttach_continuousOn (x₀ : Z.lower) :
    ContinuousOn (referenceAttach D k x₀) ReferenceBase := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun z : ReferenceBase => referenceAttach D k x₀ z.val)
  rw [funext (referenceAttach_on D k x₀)]
  exact continuous_subtype_val.comp (attachingHomeomorph D k).symm.continuous

theorem referenceAttach_injOn (x₀ : Z.lower) : InjOn (referenceAttach D k x₀) ReferenceBase := by
  intro z hz w hw h
  rw [referenceAttach_on D k x₀ ⟨z,hz⟩,referenceAttach_on D k x₀ ⟨w,hw⟩] at h
  exact congrArg Subtype.val ((attachingHomeomorph D k).symm.injective (Subtype.ext h))

def baseEuclidean : Euclidean4 ≃ₜ Base :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)).toHomeomorph

variable [ChartedSpace Euclidean4 P]

theorem attaching_interior_of_reference (c : TopCertificate Z) (x : pairAttachingRegion D k)
    (hx : (attachingHomeomorph D k x).val ∈ interior ReferenceBase) :
    x.val ∈ interior (pairAttachingRegion D k) := by
  let V : Set Euclidean4 := baseEuclidean ⁻¹' interior ReferenceBase
  let f : Euclidean4 → Z.lower := referenceAttach D k x.val ∘ baseEuclidean
  have hV : IsOpen V := isOpen_interior.preimage baseEuclidean.continuous
  have hf : ContinuousOn f V := (referenceAttach_continuousOn D k x.val).comp
    baseEuclidean.continuous.continuousOn (fun y hy => interior_subset hy)
  have hinj : InjOn f V := by
    intro y hy z hz h
    exact baseEuclidean.injective (referenceAttach_injOn D k x.val (interior_subset hy) (interior_subset hz) h)
  have hside : ∀ y ∈ V, (f y).val ∉ Z.side := by
    intro y hy
    change (referenceAttach D k x.val (baseEuclidean y)).val ∉ Z.side
    rw [referenceAttach_on D k x.val ⟨baseEuclidean y,interior_subset hy⟩]
    exact pairAttachingRegion_off_side D k _
  have hopen := revH6_lower_open_image Z c hV f hf hinj hside
  have hmem : x.val ∈ f '' V := by
    refine ⟨baseEuclidean.symm (attachingHomeomorph D k x).val,?_,?_⟩
    · change baseEuclidean (baseEuclidean.symm (attachingHomeomorph D k x).val) ∈ interior ReferenceBase
      rwa [Homeomorph.apply_symm_apply]
    · change referenceAttach D k x.val (baseEuclidean (baseEuclidean.symm _)) = x.val
      rw [Homeomorph.apply_symm_apply,referenceAttach_on D k x.val (attachingHomeomorph D k x),
        Homeomorph.symm_apply_apply]
  have hsub : f '' V ⊆ pairAttachingRegion D k := by
    rintro y ⟨z,hz,rfl⟩
    change referenceAttach D k x.val (baseEuclidean z) ∈ _
    rw [referenceAttach_on D k x.val ⟨baseEuclidean z,interior_subset hz⟩]
    exact ((attachingHomeomorph D k).symm _).property
  exact interior_maximal hsub hopen hmem

theorem reference_interior_of_attaching (c : TopCertificate Z) (x : pairAttachingRegion D k)
    (hx : x.val ∈ interior (pairAttachingRegion D k)) :
    (attachingHomeomorph D k x).val ∈ interior ReferenceBase := by
  obtain ⟨e,hxe,_⟩ := c.lower_manifold x.val (pairAttachingRegion_off_side D k x)
  let V : Set Euclidean4 := e.target ∩ e.symm ⁻¹' interior (pairAttachingRegion D k)
  let g : Euclidean4 → Base := referenceCoordinate D k ∘ e.symm
  have hV : IsOpen V := e.isOpen_inter_preimage_symm isOpen_interior
  have hg : ContinuousOn g V := (referenceCoordinate_continuousOn D k).comp
    (e.continuousOn_symm.mono inter_subset_left) (fun y hy => interior_subset hy.2)
  have hinj : InjOn g V := by
    intro y hy z hz h
    exact e.symm.injOn hy.1 hz.1
      (referenceCoordinate_injOn D k (interior_subset hy.2) (interior_subset hz.2) h)
  have hdim : Module.finrank ℝ Euclidean4 = Module.finrank ℝ Base := by
    simpa only using (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)).toLinearEquiv.finrank_eq
  have hopen := DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq hdim hV hg hinj
  have hmem : (attachingHomeomorph D k x).val ∈ g '' V := by
    refine ⟨e x.val,⟨e.map_source hxe,?_⟩,?_⟩
    · change e.symm (e x.val) ∈ interior (pairAttachingRegion D k)
      rwa [e.left_inv hxe]
    · change referenceCoordinate D k (e.symm (e x.val)) = _
      rw [e.left_inv hxe,referenceCoordinate_on]
  have hsub : g '' V ⊆ ReferenceBase := by
    rintro y ⟨z,hz,rfl⟩
    change referenceCoordinate D k (e.symm z) ∈ ReferenceBase
    rw [referenceCoordinate_on D k ⟨e.symm z,interior_subset hz.2⟩]
    exact (attachingHomeomorph D k _).property
  exact interior_maximal hsub hopen hmem

theorem actualLensHeight_zero_iff (c : TopCertificate Z) (x : pairAttachingRegion D k) :
    actualLensHeight D k x = 0 ↔ x.val ∈ frontier (pairAttachingRegion D k) := by
  change φstd (attachingHomeomorph D k x).val = 0 ↔ _
  rw [referenceHeight_zero_iff,frontier, (pairAttachingRegion_closed D k).closure_eq]
  change _ ↔ x.val ∈ pairAttachingRegion D k ∧ x.val ∉ interior (pairAttachingRegion D k)
  simp only [x.property,true_and]
  exact not_congr ⟨attaching_interior_of_reference D k c x,reference_interior_of_attaching D k c x⟩

open CompactTriadInterface (Handle Foot FreeFace sphereDisk)

def referenceRoof (y : Pt) : Prop := ‖y.1.1‖+y.2 = 2 ∨ ‖y.1.2‖ = 2-y.2/2

theorem model2_formula (p : Handle 2) :
    (model2 D k p).val = chart2 (p.1.val,(model2Cylinder D k p).val) := rfl

theorem model2_sum (p : Handle 2) : ‖(model2 D k p).val.1.1‖ + (model2 D k p).val.2 =
    1+(model2Cylinder D k p).val.1 := by
  rw [model2_formula]
  change ‖(1+(model2Cylinder D k p).val.1) • p.1.val‖ +
    (1-‖p.1.val‖)*(1+(model2Cylinder D k p).val.1) = _
  rw [norm_smul_of_nonneg (by linarith [(model2Cylinder D k p).property.1])]
  ring

theorem model2_side_norm (p : Handle 2) : ‖(model2 D k p).val.1.2‖ =
    (2-(model2 D k p).val.2/2)*‖(model2Cylinder D k p).val.2‖ := by
  have ht : (model2 D k p).val.2 ≤ 2 := by
    have h := (model2 D k p).property.2.2.1
    linarith [norm_nonneg (model2 D k p).val.1.1]
  change ‖(2-(model2 D k p).val.2/2) • (model2Cylinder D k p).val.2‖ = _
  exact norm_smul_of_nonneg (by linarith : 0 ≤ 2-(model2 D k p).val.2/2) _

theorem model3_side_norm (q : Handle 3) : ‖(model3 D k q).val.1.2‖ =
    (2-(model3 D k q).val.2/2)*‖q.2.val‖ := by
  have ht : (model3 D k q).val.2 ≤ 1 := by
    have h := (model3 D k q).property.2.1
    linarith [norm_nonneg (model3 D k q).val.1.1]
  change ‖(2-(model3 D k q).val.2/2) • q.2.val‖ = _
  exact norm_smul_of_nonneg (by linarith : 0 ≤ 2-(model3 D k q).val.2/2) _

theorem model2_free_iff (p : Handle 2) : p ∈ FreeFace 2 ↔
    (model2Cylinder D k p).val.1 = 0 ∨ (model2Cylinder D k p).val.1 = 1 ∨
      ‖(model2Cylinder D k p).val.2‖ = 1 := by
  have hb := cylBall_boundary (model2Cylinder D k p)
  rw [show cylBall (model2Cylinder D k p) = diskCell 3 (normalize2 D k p).2 from
    cylBall.apply_symm_apply _] at hb
  have hn : ‖(normalize2 D k p).2.val‖ = ‖p.2.val‖ :=
    coneSphereHomeomorph_norm ((D.alongPair k).change referenceAlong) (D.along k (CompactTriadInterface.zeroDisk 2)) p.2
  change ‖p.2.val‖ = 1 ↔ _
  constructor
  · intro h
    exact (hb.2 (by change ‖(normalize2 D k p).2.val‖ = 1; rwa [hn])).2
  · intro h
    have he := hb.1 ⟨(model2Cylinder D k p).property,h⟩
    change ‖(normalize2 D k p).2.val‖ = 1 at he
    rwa [hn] at he

theorem model2_roof_iff (p : Handle 2) : referenceRoof (model2 D k p).val ↔
    (model2Cylinder D k p).val.1 = 1 ∨ ‖(model2Cylinder D k p).val.2‖ = 1 := by
  have ht : (model2 D k p).val.2 ≤ 2 := by
    have h := (model2 D k p).property.2.2.1
    linarith [norm_nonneg (model2 D k p).val.1.1]
  unfold referenceRoof
  rw [model2_sum,model2_side_norm]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; nlinarith
  · rintro (h | h)
    · left; linarith
    · right; rw [h,mul_one]

theorem model3_roof_iff (q : Handle 3) : referenceRoof (model3 D k q).val ↔ q ∈ FreeFace 3 := by
  have ht : (model3 D k q).val.2 ≤ 1 := by
    have h := (model3 D k q).property.2.1
    linarith [norm_nonneg (model3 D k q).val.1.1]
  have hs := (model3 D k q).property.2.1
  change (_ = 2 ∨ _ = _) ↔ ‖q.2.val‖ = 1
  rw [model3_side_norm]
  constructor
  · rintro (h | h)
    · linarith
    · nlinarith
  · intro h; right; rw [h,mul_one]

theorem model2_open3 (p : Handle 2) (hs : (model2Cylinder D k p).val.1 = 0)
    (hr : ¬ referenceRoof (model2 D k p).val) :
    D.cell2 (D.matching k,p) ∈ D.cell3 '' {q | q.2 ∈ openFoot 3} := by
  have h2 := (model2 D k p).property
  have hsum := model2_sum D k p
  have h3 : (model2 D k p).val ∈ H3 := ⟨h2.1,by linarith,h2.2.2.2⟩
  let q := (model3 D k).symm ⟨(model2 D k p).val,h3⟩
  have he : (model3 D k q).val = (model2 D k p).val :=
    congrArg (fun y : H3 => y.val) ((model3 D k).apply_symm_apply _)
  obtain ⟨c,a,hp,hq⟩ := model_cross_only D k p q he
  have ha : ‖a.val‖ < 1 := by
    have hside : ‖(model3 D k q).val.1.2‖ < 2-(model3 D k q).val.2/2 := by
      rw [he]
      exact lt_of_le_of_ne h2.2.2.2 (fun h => hr (Or.inr h))
    have htime : (model3 D k q).val.2 ≤ 1 := by
      have h := (model3 D k q).property.2.1
      linarith [norm_nonneg (model3 D k q).val.1.1]
    rw [model3_side_norm,hq] at hside
    change (2-(model3 D k (sphereDisk (D.across k c),a)).val.2/2)*‖a.val‖ < _ at hside
    rw [hq] at htime
    nlinarith
  refine ⟨(k,(sphereDisk (D.across k c),a)),⟨?_,ha⟩,?_⟩
  · have h := (D.across k c).property
    change dist (D.across k c).val 0 = 1 at h
    rwa [dist_zero_right] at h
  · rw [hp]; exact D.crossing k c a

theorem model2_base_open (p : Handle 2) (hp : p ∈ Foot 2)
    (hr : ¬ referenceRoof (model2 D k p).val) :
    D.cell2 (D.matching k,p) ∈ D.cell2 '' {q | q.2 ∈ openFoot 2} ∪ D.cell3 '' {q | q.2 ∈ openFoot 3} := by
  by_cases hs : (model2Cylinder D k p).val.1 = 0
  · exact Or.inr (model2_open3 D k p hs hr)
  · left
    refine ⟨(D.matching k,p),⟨hp,?_⟩,rfl⟩
    have hn : ‖p.2.val‖ ≤ 1 := by
      have h := p.2.property
      change dist p.2.val 0 ≤ 1 at h
      rwa [dist_zero_right] at h
    apply lt_of_le_of_ne hn
    intro he
    have hf : p ∈ FreeFace 2 := he
    rcases (model2_free_iff D k p).1 hf with h | h | h
    · exact hs h
    · exact hr ((model2_roof_iff D k p).2 (Or.inl h))
    · exact hr ((model2_roof_iff D k p).2 (Or.inr h))

theorem pair_cell2_index (j : Fin D.two) (p : Handle 2)
    (h : D.cell2 (j,p) ∈ pairCarrier D k) : j = D.matching k := by
  rcases h with ⟨r,hr⟩ | ⟨r,hr⟩
  · exact (Prod.mk.inj (D.cell2_embedding.injective hr)).1.symm
  · exact (D.crossing_only k r j p hr).1

theorem pair_cell3_index (l : Fin D.three) (p : Handle 3)
    (h : D.cell3 (l,p) ∈ pairCarrier D k) : l = k := by
  by_contra hn
  exact Set.disjoint_left.1 (pairCarrier_disjoint D hn) (Or.inr ⟨p,rfl⟩) h

theorem referencePair_of_cell2 (q : Quotient (pairSetoid D k)) (p : Handle 2)
    (h : (pairHomeomorph D k q).val = D.cell2 (D.matching k,p)) :
    (referencePairHomeomorph D k q).val = (model2 D k p).val := by
  have hq : q = Quotient.mk _ (.inl p) := (pairHomeomorph D k).injective (Subtype.ext h)
  rw [hq]; rfl

theorem referencePair_of_cell3 (q : Quotient (pairSetoid D k)) (p : Handle 3)
    (h : (pairHomeomorph D k q).val = D.cell3 (k,p)) :
    (referencePairHomeomorph D k q).val = (model3 D k p).val := by
  have hq : q = Quotient.mk _ (.inr p) := (pairHomeomorph D k).injective (Subtype.ext h)
  rw [hq]; rfl

theorem reference_base_roof (q : Quotient (pairSetoid D k))
    (hb : (pairHomeomorph D k q).val ∈ range D.baseMap)
    (hn : (pairHomeomorph D k q).val ∉ D.cell2 '' {q | q.2 ∈ openFoot 2} ∪ D.cell3 '' {q | q.2 ∈ openFoot 3}) :
    referenceRoof (referencePairHomeomorph D k q).val := by
  induction q using Quotient.inductionOn with | h q =>
    cases q with
    | inl p =>
      change referenceRoof (model2 D k p).val
      by_contra hr
      obtain ⟨b,hb⟩ := hb
      have hp := (D.cell2_base (D.matching k,p) b hb.symm).1
      exact hn (model2_base_open D k p hp hr)
    | inr p =>
      change referenceRoof (model3 D k p).val
      by_contra hr
      obtain ⟨b,hb⟩ := hb
      have hp := (D.cell3_base (k,p) b hb.symm).1
      have hco : ‖p.2.val‖ < 1 := lt_of_le_of_ne (disk2_norm_le p.2)
        (fun he => hr ((model3_roof_iff D k p).2 he))
      exact hn (Or.inr ⟨(k,p),⟨hp,hco⟩,rfl⟩)

theorem reference_upper_roof (q : Quotient (pairSetoid D k))
    (hu : (pairHomeomorph D k q).val ∈ Z.upper) :
    referenceRoof (referencePairHomeomorph D k q).val := by
  rw [D.upper_eq] at hu
  rcases hu with (hb | h2) | h3
  · obtain ⟨b,hb1,hbe⟩ := hb.1
    exact reference_base_roof D k q ⟨b,hbe⟩ hb.2
  · obtain ⟨⟨j,p⟩,hp,hpe⟩ := h2.1
    have hj : j = D.matching k := pair_cell2_index D k j p (by rw [hpe]; exact (pairHomeomorph D k q).property)
    subst j
    rw [referencePair_of_cell2 D k q p hpe.symm]
    by_contra hr
    have hs : (model2Cylinder D k p).val.1 = 0 := by
      rcases (model2_free_iff D k p).1 hp with h | h | h
      · exact h
      · exact (hr ((model2_roof_iff D k p).2 (Or.inl h))).elim
      · exact (hr ((model2_roof_iff D k p).2 (Or.inr h))).elim
    apply h2.2
    rw [← hpe]
    exact model2_open3 D k p hs hr
  · obtain ⟨⟨l,p⟩,hp,hpe⟩ := h3
    have hl : l = k := pair_cell3_index D k l p (by rw [hpe]; exact (pairHomeomorph D k q).property)
    subst l
    rw [referencePair_of_cell3 D k q p hpe.symm]
    exact (model3_roof_iff D k p).2 hp

theorem model2_roof_upper (p : Handle 2) (hr : referenceRoof (model2 D k p).val) :
    D.cell2 (D.matching k,p) ∈ Z.upper := by
  have hp : p ∈ FreeFace 2 := (model2_free_iff D k p).2 (Or.inr ((model2_roof_iff D k p).1 hr))
  have hn : D.cell2 (D.matching k,p) ∉ D.cell3 '' {q | q.2 ∈ openFoot 3} := by
    rintro ⟨⟨l,q⟩,hq,he⟩
    obtain ⟨hm,c,a,hq',hp'⟩ := D.crossing_only l q (D.matching k) p he
    have hl : l = k := (D.matching.injective hm).symm
    subst l
    have heq : (model3 D k q).val = (model2 D k p).val := by
      rw [hq',hp']; exact model_cross D k c a
    have hf : q ∈ FreeFace 3 := (model3_roof_iff D k q).1 (by rw [heq]; exact hr)
    exact (ne_of_lt hq.2) hf
  rw [D.upper_eq]
  exact Or.inl (Or.inr ⟨⟨(D.matching k,p),hp,rfl⟩,hn⟩)

theorem reference_roof_upper (q : Quotient (pairSetoid D k))
    (hr : referenceRoof (referencePairHomeomorph D k q).val) :
    (pairHomeomorph D k q).val ∈ Z.upper := by
  induction q using Quotient.inductionOn with | h q =>
    cases q with
    | inl p => exact model2_roof_upper D k p hr
    | inr p =>
      have hp := (model3_roof_iff D k p).1 hr
      rw [D.upper_eq]
      exact Or.inr ⟨(k,p),hp,rfl⟩

theorem reference_graph_roof (p : ReferenceBody) : p.val.2 = φstd p.val.1 ↔ referenceRoof p.val := by
  have h := (reference_body_iff p.val).1 p.property
  have hmin : φstd p.val.1 = min (2-‖p.val.1.1‖) (4-2*‖p.val.1.2‖) :=
    max_eq_right (le_min (by linarith [h.1,h.2.1]) (by linarith [h.1,h.2.2]))
  rw [hmin]
  unfold referenceRoof
  constructor
  · intro he
    rcases le_total (2-‖p.val.1.1‖) (4-2*‖p.val.1.2‖) with hh | hh
    · rw [min_eq_left hh] at he; left; linarith
    · rw [min_eq_right hh] at he; right; linarith
  · intro he
    apply le_antisymm (le_min (by linarith [h.2.1]) (by linarith [h.2.2]))
    rcases he with he | he
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

theorem actualPairLensHomeomorph_top (q : Quotient (pairSetoid D k)) :
    (pairHomeomorph D k q).val ∈ Z.upper ↔
      (actualPairLensHomeomorph D k q).val.2 = actualLensHeight D k (actualPairLensHomeomorph D k q).val.1 := by
  have hg : (actualPairLensHomeomorph D k q).val.2 = actualLensHeight D k (actualPairLensHomeomorph D k q).val.1 ↔
      referenceRoof (referencePairHomeomorph D k q).val := by
    change (referencePairHomeomorph D k q).val.2 = φstd
      (attachingHomeomorph D k ((attachingHomeomorph D k).symm
        (referenceLensHomeomorph (referencePairHomeomorph D k q)).val.1)).val ↔ _
    rw [Homeomorph.apply_symm_apply]
    exact reference_graph_roof _
  exact ⟨fun h => hg.2 (reference_upper_roof D k q h),fun h => reference_roof_upper D k q (hg.1 h)⟩

def actualPairLensModel (c : TopCertificate Z) : PairLensModel D k where
  height := actualLensHeight D k
  nonneg x := φstd_nonneg _
  zero_iff := actualLensHeight_zero_iff D k c
  e := actualPairLensHomeomorph D k
  rel := actualPairLensHomeomorph_rel D k
  top := actualPairLensHomeomorph_top D k

theorem pairModelStatement_holds : PairModelStatement := by
  intro P _ _ _ U Z c D k
  exact ⟨actualPairLensModel D k c⟩

theorem cancellationProductTarget_holds : cancellationProductTarget :=
  cancellationProduct_of_pairModel pairModelStatement_holds

end Poincare4D.Section10H6
