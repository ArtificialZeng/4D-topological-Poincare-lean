import H6CModelQuotient
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric TopologicalSpace
open DifferentialGeometry.Topology (Disk)
namespace Poincare4D.Section10H6
open Section10Skeleton ProperCobordism
open CompactTriadInterface (Handle Foot sphereDisk)
open RefGeometry

def ReferenceBase : Set Base := {z | ‖z.1‖ ≤ 2 ∧ ‖z.2‖ ≤ 2}
abbrev ReferenceLens := {p : ReferenceBase × ℝ // 0 ≤ p.2 ∧ p.2 ≤ φstd p.1.val}

theorem reference_body_iff (p : Pt) : p ∈ H2 ∪ H3 ↔
    0 ≤ p.2 ∧ ‖p.1.1‖ + p.2 ≤ 2 ∧ ‖p.1.2‖ ≤ 2-p.2/2 := by
  constructor
  · rintro (h | h)
    · exact ⟨h.1,h.2.2⟩
    · exact ⟨h.1,le_trans h.2.1 (by norm_num),h.2.2⟩
  · rintro ⟨h0,h1,h2⟩
    by_cases ht : 1 ≤ ‖p.1.1‖+p.2
    · exact Or.inl ⟨h0,ht,h1,h2⟩
    · exact Or.inr ⟨h0,le_of_not_ge ht,h2⟩

def referenceLensHomeomorph : ReferenceBody ≃ₜ ReferenceLens where
  toFun p := ⟨(⟨p.val.1,by
    have h := (reference_body_iff p.val).1 p.property
    exact ⟨by linarith [h.1,h.2.1],by linarith [h.1,h.2.2]⟩⟩,p.val.2),
    ((reference_body_iff p.val).1 p.property).1,
    le_max_of_le_right (le_min (by linarith [((reference_body_iff p.val).1 p.property).2.1])
      (by linarith [((reference_body_iff p.val).1 p.property).2.2]))⟩
  invFun p := ⟨(p.val.1.val,p.val.2),by
    apply (reference_body_iff _).2
    have hm : φstd p.val.1.val = min (2-‖p.val.1.val.1‖) (4-2*‖p.val.1.val.2‖) :=
      max_eq_right (le_min (by linarith [p.val.1.property.1]) (by linarith [p.val.1.property.2]))
    have ht := p.property.2
    rw [hm] at ht
    have hb := le_min_iff.1 ht
    exact ⟨p.property.1,by linarith [hb.1],by linarith [hb.2]⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)

variable {P : Type} [TopologicalSpace P] {U : Opens P} {Z : RelTriad U}
variable (D : CancellingPresentation Z) (k : Fin D.three)

def model2Cylinder (p : Handle 2) : cyl := cylBall.symm (diskCell 3 (normalize2 D k p).2)
def model3Cone (q : Handle 3) : cone3 := coneBall.symm (diskCell 3 (normalize3 D k q).1)

theorem model2_time_iff (p : Handle 2) : (model2 D k p).val.2 = 0 ↔ p ∈ Foot 2 := by
  change (1-‖p.1.val‖)*(1+(model2Cylinder D k p).val.1) = 0 ↔ ‖p.1.val‖ = 1
  have hpos : 0 < 1+(model2Cylinder D k p).val.1 := by linarith [(model2Cylinder D k p).property.1]
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · exact (hpos.ne' h).elim
  · intro h; left; linarith

theorem model3_time (q : Handle 3) : (model3 D k q).val.2 = (model3Cone D k q).val.2 := rfl

theorem model3_foot_iff (q : Handle 3) : q ∈ Foot 3 ↔ (model3Cone D k q).val ∈ cone3Boundary := by
  have hb := coneBall_boundary (model3Cone D k q)
  rw [show coneBall (model3Cone D k q) = diskCell 3 (normalize3 D k q).1 from
    coneBall.apply_symm_apply _] at hb
  have hn : ‖(normalize3 D k q).1.val‖ = ‖q.1.val‖ := coneSphereHomeomorph_norm _ _ _
  change ‖q.1.val‖ = 1 ↔ _
  rw [hb]
  change ‖q.1.val‖ = 1 ↔ ‖(normalize3 D k q).1.val‖ = 1
  rw [hn]

theorem model3_slope (q : Handle 3)
    (hq : ‖(model3Cone D k q).val.1‖ + (model3Cone D k q).val.2 = 1) :
    ∃ c : Disk 2, c.val = (model3Cone D k q).val.1 ∧ q = (sphereDisk (D.across k c),q.2) := by
  let c : Disk 2 := ⟨(model3Cone D k q).val.1,by
    change dist _ 0 ≤ 1
    rw [dist_zero_right]
    linarith [(model3Cone D k q).property.1]⟩
  have hc : model3Cone D k q = slope c := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (model3Cone D k q).val.2 = 1-‖c.val‖
      dsimp [c]
      linarith
  have hn : normalize3 D k q = (sphereDisk (referenceAcross.first c),q.2) := by
    apply Prod.ext
    · apply (diskCell 3).injective
      have he := coneBall.apply_symm_apply (diskCell 3 (normalize3 D k q).1)
      change coneBall (model3Cone D k q) = _ at he
      rw [hc] at he
      exact he.symm
    · rfl
  exact ⟨c,rfl,(normalize3 D k).injective (hn.trans (normalize3_cross D k c q.2).symm)⟩

theorem model3_cross_time (c a : Disk 2) :
    (model3 D k (sphereDisk (D.across k c),a)).val.2 = 1-‖c.val‖ := by
  change (reference3 (normalize3 D k _)).val.2 = _
  rw [normalize3_cross]
  exact congrArg (fun p : Pt => p.2) (reference3_cross c a)

theorem model3_time_iff (q : Handle 3) :
    (model3 D k q).val.2 = 0 ↔ q ∈ threeExposedFoot D k := by
  constructor
  · intro ht
    have hfoot : q ∈ Foot 3 := (model3_foot_iff D k q).2
      ⟨(model3Cone D k q).property,Or.inl ((model3_time D k q).symm.trans ht)⟩
    refine ⟨hfoot,?_⟩
    rintro ⟨c,a,hc,rfl⟩
    rw [model3_cross_time] at ht
    linarith
  · rintro ⟨hfoot,hno⟩
    rcases ((model3_foot_iff D k q).1 hfoot).2 with ht | ht
    · exact (model3_time D k q).trans ht
    · obtain ⟨c,hc,hq⟩ := model3_slope D k q ht
      have hnot : ¬ ‖c.val‖ < 1 := fun h => hno ⟨c,q.2,h,hq⟩
      have hn : ‖c.val‖ = 1 := le_antisymm (disk2_norm_le c) (le_of_not_gt hnot)
      rw [← hc,hn] at ht
      rw [model3_time]
      linarith

variable [T2Space P]

theorem referencePair_base_iff (q : Quotient (pairSetoid D k)) :
    (pairHomeomorph D k q).val ∈ range D.baseMap ↔ (referencePairHomeomorph D k q).val.2 = 0 := by
  induction q using Quotient.inductionOn with | h q =>
    cases q with
    | inl p =>
      change D.cell2 (D.matching k,p) ∈ range D.baseMap ↔ (model2 D k p).val.2 = 0
      rw [model2_time_iff]
      exact ⟨fun ⟨b,hb⟩ => (D.cell2_base _ b hb.symm).1, D.foot2 (D.matching k,p)⟩
    | inr q =>
      change D.cell3 (k,q) ∈ range D.baseMap ↔ (model3 D k q).val.2 = 0
      rw [three_mem_base_iff,model3_time_iff]

def footQuotient (x : pairAttachingRegion D k) : Quotient (pairSetoid D k) :=
  (pairHomeomorph D k).symm ⟨D.baseMap (x.val,1),x.property⟩

theorem footQuotient_bottom (x : pairAttachingRegion D k) :
    (referencePairHomeomorph D k (footQuotient D k x)).val.2 = 0 := by
  apply (referencePair_base_iff D k _).1
  change (pairHomeomorph D k ((pairHomeomorph D k).symm _)).val ∈ _
  rw [Homeomorph.apply_symm_apply]
  exact ⟨(x.val,1),rfl⟩

def attachingReference (x : pairAttachingRegion D k) : ReferenceBase :=
  (referenceLensHomeomorph (referencePairHomeomorph D k (footQuotient D k x))).val.1

theorem attachingReference_continuous : Continuous (attachingReference D k) := by
  have hf : Continuous (footQuotient D k) :=
    (pairHomeomorph D k).symm.continuous.comp
      ((D.baseMap.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _)
  exact continuous_fst.comp (continuous_subtype_val.comp (referenceLensHomeomorph.continuous.comp
    ((referencePairHomeomorph D k).continuous.comp hf)))

theorem attachingReference_injective : Injective (attachingReference D k) := by
  intro x y h
  have hb : referencePairHomeomorph D k (footQuotient D k x) =
      referencePairHomeomorph D k (footQuotient D k y) := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z : ReferenceBase => z.val) h
    · rw [footQuotient_bottom,footQuotient_bottom]
  have hq := (referencePairHomeomorph D k).injective hb
  have ha := congrArg (fun q => (pairHomeomorph D k q).val) hq
  simp only [footQuotient,Homeomorph.apply_symm_apply] at ha
  exact Subtype.ext (Prod.mk.inj (D.base_embedding.injective ha)).1

theorem attachingReference_surjective : Surjective (attachingReference D k) := by
  intro z
  let p : ReferenceBody := referenceLensHomeomorph.symm ⟨(z,0),le_rfl,φstd_nonneg z.val⟩
  let q := (referencePairHomeomorph D k).symm p
  have ht : (referencePairHomeomorph D k q).val.2 = 0 := by
    rw [show referencePairHomeomorph D k q = p from Homeomorph.apply_symm_apply _ _]
    rfl
  obtain ⟨b,hb⟩ := (referencePair_base_iff D k q).2 ht
  have hbmem : D.baseMap b ∈ pairCarrier D k := by rw [hb]; exact (pairHomeomorph D k q).property
  have hb1 := (pair_base_top_off_side D k b hbmem).1
  let x : pairAttachingRegion D k := ⟨b.1,by
    change D.baseMap (b.1,1) ∈ pairCarrier D k
    simpa only [← hb1] using hbmem⟩
  have hx : footQuotient D k x = q := by
    apply (pairHomeomorph D k).injective
    change (pairHomeomorph D k ((pairHomeomorph D k).symm _)) = _
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    simpa only [x,← hb1] using hb
  refine ⟨x,?_⟩
  change (referenceLensHomeomorph (referencePairHomeomorph D k (footQuotient D k x))).val.1 = z
  rw [hx,show referencePairHomeomorph D k q = p from Homeomorph.apply_symm_apply _ _]
  change (referenceLensHomeomorph (referenceLensHomeomorph.symm _)).val.1 = _
  rw [Homeomorph.apply_symm_apply]

def attachingHomeomorph : pairAttachingRegion D k ≃ₜ ReferenceBase := by
  letI : CompactSpace Z.lower := isCompact_iff_compactSpace.mp Z.lower_compact
  letI : CompactSpace (pairAttachingRegion D k) :=
    isCompact_iff_compactSpace.mp (pairAttachingRegion_closed D k).isCompact
  exact (attachingReference_continuous D k).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (attachingReference D k)
      ⟨attachingReference_injective D k,attachingReference_surjective D k⟩)

def actualLensHeight : C(pairAttachingRegion D k,ℝ) :=
  ⟨fun x => φstd (attachingHomeomorph D k x).val,
    continuous_φstd.comp (continuous_subtype_val.comp (attachingHomeomorph D k).continuous)⟩

def actualLensBaseChange : ReferenceLens ≃ₜ PairLens D k (actualLensHeight D k) where
  toFun p := ⟨((attachingHomeomorph D k).symm p.val.1,p.val.2),p.property.1,by
    change p.val.2 ≤ φstd (attachingHomeomorph D k ((attachingHomeomorph D k).symm p.val.1)).val
    rw [Homeomorph.apply_symm_apply]; exact p.property.2⟩
  invFun p := ⟨(attachingHomeomorph D k p.val.1,p.val.2),p.property⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext ((attachingHomeomorph D k).apply_symm_apply _) rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext ((attachingHomeomorph D k).symm_apply_apply _) rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((attachingHomeomorph D k).symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((attachingHomeomorph D k).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)

def actualPairLensHomeomorph : Quotient (pairSetoid D k) ≃ₜ PairLens D k (actualLensHeight D k) :=
  (referencePairHomeomorph D k).trans (referenceLensHomeomorph.trans (actualLensBaseChange D k))

theorem actualPairLensHomeomorph_rel (x : pairAttachingRegion D k) :
    actualPairLensHomeomorph D k (footQuotient D k x) =
      ⟨(x,0),le_rfl,φstd_nonneg (attachingHomeomorph D k x).val⟩ := by
  apply Subtype.ext
  apply Prod.ext
  · change (attachingHomeomorph D k).symm (attachingReference D k x) = x
    exact (attachingHomeomorph D k).symm_apply_apply x
  · exact footQuotient_bottom D k x

end Poincare4D.Section10H6
