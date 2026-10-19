import Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CassonCapFreeBoundary
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonDesignRealization.ArbitraryFinite
open CassonDesignRealization.ArbitraryTree

/-- The literal free boundary of the original product handle. -/
abbrev FreeFace (n : ℕ) :=
  closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n) × sphere (0 : ℂ) normalRadius

/-- The relative interior of that solid torus, retaining its original topology. -/
abbrev OpenFreeFace (n : ℕ) :=
  ball (0 : ℂ) (FiniteKinkPorts.outerRadius n) × sphere (0 : ℂ) normalRadius

def freeFaceInclusion (n : ℕ) : C(OpenFreeFace n,CompactHandle n) :=
  ⟨fun p => (⟨p.1,ball_subset_closedBall p.1.property⟩,
    ⟨p.2,sphere_subset_closedBall p.2.property⟩),
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩

private theorem subtype_homeomorph_maps_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K L : Set E} (e : K ≃ₜ L) {x : K} (hx : x.val ∈ interior K) :
    (e x).val ∈ interior L := by
  let f : E → E := Function.extend (Subtype.val : K → E)
    (fun y => (e y).val) (fun _ => 0)
  have hfe (y : K) : f y.val = (e y).val :=
    Subtype.val_injective.extend_apply _ _ y
  have hf : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.continuous using 1
    funext y
    exact hfe y
  have hi : InjOn f K := by
    intro u hu v hv huv
    have he : e ⟨u,hu⟩ = e ⟨v,hv⟩ := by
      apply Subtype.ext
      exact (hfe ⟨u,hu⟩).symm.trans (huv.trans (hfe ⟨v,hv⟩))
    exact congrArg Subtype.val (e.injective he)
  have hopen : IsOpen (f '' interior K) :=
    invariance_of_domain_isOpen_image_of_finrank_eq rfl isOpen_interior
      (hf.mono interior_subset) (hi.mono interior_subset)
  have hsub : f '' interior K ⊆ L := by
    rintro y ⟨z,hz,rfl⟩
    rw [hfe ⟨z,interior_subset hz⟩]
    exact (e ⟨z,interior_subset hz⟩).property
  have hmem : (e x).val ∈ f '' interior K := ⟨x.val,hx,hfe x⟩
  exact (hopen.subset_interior_iff.mpr hsub) hmem

private theorem subtype_homeomorph_interior_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K L : Set E} (e : K ≃ₜ L) (x : K) :
    (e x).val ∈ interior L ↔ x.val ∈ interior K := by
  constructor
  · intro hx
    simpa only [e.symm_apply_apply] using
      subtype_homeomorph_maps_interior e.symm hx
  · exact subtype_homeomorph_maps_interior e

private theorem bidisk_homeomorph_boundary_iff
    {a b c d : ℝ}
    (e : (closedBall (0 : ℂ) a × closedBall (0 : ℂ) b) ≃ₜ
      (closedBall (0 : ℂ) c × closedBall (0 : ℂ) d))
    (x : closedBall (0 : ℂ) a × closedBall (0 : ℂ) b) :
    (‖((e x).1 : ℂ)‖ = c ∨ ‖((e x).2 : ℂ)‖ = d) ↔
      (‖(x.1 : ℂ)‖ = a ∨ ‖(x.2 : ℂ)‖ = b) := by
  let p := Homeomorph.Set.prod (closedBall (0 : ℂ) a) (closedBall (0 : ℂ) b)
  let q := Homeomorph.Set.prod (closedBall (0 : ℂ) c) (closedBall (0 : ℂ) d)
  let h := p.trans (e.trans q.symm)
  have hi := subtype_homeomorph_interior_iff h (p.symm x)
  change ((↑(e x).1,↑(e x).2) : ℂ × ℂ) ∈
    interior (closedBall (0 : ℂ) c ×ˢ closedBall (0 : ℂ) d) ↔
    ((↑x.1,↑x.2) : ℂ × ℂ) ∈
      interior (closedBall (0 : ℂ) a ×ˢ closedBall (0 : ℂ) b) at hi
  simp only [interior_prod_eq, interior_closedBall', mem_prod, mem_ball_zero_iff] at hi
  have ha := mem_closedBall_zero_iff.mp x.1.property
  have hb := mem_closedBall_zero_iff.mp x.2.property
  have hc := mem_closedBall_zero_iff.mp (e x).1.property
  have hd := mem_closedBall_zero_iff.mp (e x).2.property
  constructor
  · intro hh
    by_contra hn
    have hx : ‖(x.1 : ℂ)‖ < a ∧ ‖(x.2 : ℂ)‖ < b :=
      ⟨lt_of_le_of_ne ha (fun h => hn (Or.inl h)),
        lt_of_le_of_ne hb (fun h => hn (Or.inr h))⟩
    rcases hh with hh | hh
    · exact (ne_of_lt (hi.mpr hx).1) hh
    · exact (ne_of_lt (hi.mpr hx).2) hh
  · intro hh
    by_contra hn
    have hy : ‖((e x).1 : ℂ)‖ < c ∧ ‖((e x).2 : ℂ)‖ < d :=
      ⟨lt_of_le_of_ne hc (fun h => hn (Or.inl h)),
        lt_of_le_of_ne hd (fun h => hn (Or.inr h))⟩
    rcases hh with hh | hh
    · exact (ne_of_lt (hi.mp hy).1) hh
    · exact (ne_of_lt (hi.mp hy).2) hh

open CoreFramedTubeBridge ReferenceCancellation

private def localCapPoint {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (q : ℕ) (x : CompactHandle q) : LocalFilled sign k :=
  adjunctionCell _ _ (localChildCoordinates sign k (capCoordinates q x))

private theorem cap_eq_mappedBlock {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (q : ℕ) (x : CompactHandle q) :
    cap sign k q x = mappedBlock sign k (localCapPoint sign k q x) := by
  have h : finitePair sign (filledBlock sign k (localCapPoint sign k q x)) =
      mappedBlock sign k (localCapPoint sign k q x) :=
    quotientHomeomorphOfSameFibers_apply _ _ (projection_same_fibres sign)
      (Sum.inr ⟨k,localCapPoint sign k q x⟩)
  rw [localCapPoint,filledBlock_child] at h
  change finitePair sign (filledChild sign k (localChildCoordinates sign k (capCoordinates q x))) = _ at h
  simpa only [cap,ContinuousMap.comp_apply,filledChild,ContinuousMap.coe_mk,
    Homeomorph.symm_apply_apply,localCapPoint] using h

private theorem localPair_child_first_ne {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (z : Disk × NormalDisk (ExplicitFiniteGeneratorTubes.radius sign k)) :
    ‖((localPair sign k (adjunctionCell _ _ z)).1 : ℂ)‖ ≠ FiniteKinkPorts.outerRadius 1 := by
  intro hz
  obtain ⟨a,ha⟩ := localPair_boundary_preimage sign k (adjunctionCell _ _ z) hz
  obtain ⟨t,_,ht⟩ := (adjunction_cell_eq_lower_iff
    (attachingInclusion (ExplicitFiniteGeneratorTubes.radius sign k))
    (SingleKinkCancellation.restrictedTube (sign k)
      (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans
        (ExplicitProtectedTube.radius_lt (sign k))).le))
    (by
      intro p q h
      let p' : ExplicitProtectedTube.SolidTorus (sign k) := (p.1,
        Set.inclusion (closedBall_subset_closedBall (ExplicitFiniteGeneratorTubes.radius_lt sign k).le) p.2)
      let q' : ExplicitProtectedTube.SolidTorus (sign k) := (q.1,
        Set.inclusion (closedBall_subset_closedBall (ExplicitFiniteGeneratorTubes.radius_lt sign k).le) q.2)
      have hpq : ExplicitProtectedTube.tube (sign k) p' = ExplicitProtectedTube.tube (sign k) q' :=
        Subtype.ext h
      have he := (ExplicitProtectedTube.isClosedEmbedding_tube (sign k)).injective hpq
      exact Prod.ext (congrArg (fun t : ExplicitProtectedTube.SolidTorus (sign k) => t.1) he)
        (Subtype.ext (congrArg (fun t : ExplicitProtectedTube.SolidTorus (sign k) => (t.2 : ℂ)) he))) z
    (outerMark (sign k) (FiniteSingleCancellation.outerCoordinates a))).mp ha
  apply ExplicitProtectedTube.tube_avoids_collar (sign k)
    (t.1,Set.inclusion
      (closedBall_subset_closedBall (ExplicitFiniteGeneratorTubes.radius_lt sign k).le) t.2)
  have ht' : (ExplicitProtectedTube.tube (sign k)
      (t.1,Set.inclusion
        (closedBall_subset_closedBall (ExplicitFiniteGeneratorTubes.radius_lt sign k).le) t.2) :
        GlobalSelfPlumbing.Space (sign k)) =
      outerMark (sign k) (FiniteSingleCancellation.outerCoordinates a) := ht
  rw [ht']
  exact ⟨(FiniteSingleCancellation.outerCoordinates a,0),
    GlobalPlumbingCollar.collar_zero (sign k) (FiniteSingleCancellation.outerCoordinates a)⟩

private theorem localPair_child_normal_iff {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (z : Disk × NormalDisk (ExplicitFiniteGeneratorTubes.radius sign k)) :
    ‖((localPair sign k (adjunctionCell _ _ z)).2 : ℂ)‖ = normalRadius ↔
      ‖(z.2 : ℂ)‖ = ExplicitFiniteGeneratorTubes.radius sign k := by
  let C := SingleKinkCancellation.cancellation (sign k)
    (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    (((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans
      (ExplicitProtectedTube.radius_lt (sign k))).le)
  let H := C.symm.trans (localPair sign k)
  have h := bidisk_homeomorph_boundary_iff H (C (adjunctionCell _ _ z))
  have hC : ‖((C (adjunctionCell _ _ z)).1 : ℂ)‖ ≠ 2 := by
    change ‖(SingleKinkCancellation.diskShift z.1 : ℂ)‖ ≠ 2
    have hb := mem_closedBall_zero_iff.mp (SingleKinkCancellation.diskShift z.1).property
    linarith
  have hnormal : (C (adjunctionCell _ _ z)).2 = z.2 := rfl
  simpa only [H,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,
    localPair_child_first_ne sign k z,false_or,hC,hnormal] using h

private theorem localChildCoordinates_normal {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (q : ℕ) (x : CompactHandle q) :
    ((localChildCoordinates sign k (capCoordinates q x)).2 : ℂ) =
      (ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (x.2 : ℂ) := by
  change (ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) •
    ((FiniteKinkPlumbing.zeroHomeomorph (Fin.elim0 : Fin 0 → Bool)
      ((zeroParentCoordinates Fin.elim0).symm (CassonMarkedFamily.Arbitrary.baseRescale q x))).2 : ℂ) = _
  have he := (zeroParentCoordinates Fin.elim0).apply_symm_apply
    (CassonMarkedFamily.Arbitrary.baseRescale q x)
  have hn := congrArg (fun p : CompactHandle 0 => (p.2 : ℂ)) he
  exact congrArg ((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • ·) hn

/-- Boundary recognition for the SAME actual cap. It is obtained from intrinsic
boundary preservation between its actual cancellation and marked coordinates. -/
theorem cap_free_boundary_iff {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (q : ℕ) (x : CompactHandle q) :
    ‖((cap sign k q x).2 : ℂ)‖ = normalRadius ↔ ‖(x.2 : ℂ)‖ = normalRadius := by
  rw [cap_eq_mappedBlock]
  change ‖(innerPhaseExtension sign k
    (localPair sign k (localCapPoint sign k q x)).1 : Circle) *
      ((localPair sign k (localCapPoint sign k q x)).2 : ℂ)‖ = normalRadius ↔ _
  rw [norm_mul,Circle.norm_coe,one_mul]
  rw [localCapPoint,localPair_child_normal_iff,localChildCoordinates_normal]
  rw [norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k)
      (by norm_num [normalRadius] : 0 < normalRadius))]
  constructor
  · intro he
    have hr := ExplicitFiniteGeneratorTubes.radius_pos sign k
    have hn : 0 < normalRadius := by norm_num [normalRadius]
    apply mul_left_cancel₀ (ne_of_gt (div_pos hr hn))
    exact he.trans (div_mul_cancel₀ (ExplicitFiniteGeneratorTubes.radius sign k) hn.ne').symm
  · intro he
    rw [he,div_mul_cancel₀ _ (by norm_num [normalRadius] : normalRadius ≠ 0)]

/-- Every point of this same cap avoids the complete retained attaching face. -/
theorem cap_first_norm_lt {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (q : ℕ) (x : CompactHandle q) :
    ‖((cap sign k q x).1 : ℂ)‖ < FiniteKinkPorts.outerRadius n := by
  apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp (cap sign k q x).1.property)
  intro he
  let a : FiniteKinkPorts.OuterTorus n :=
    (⟨(cap sign k q x).1,mem_sphere_zero_iff_norm.mpr he⟩,(cap sign k q x).2)
  exact outer_not_mem_cap sign k q a ⟨x,rfl⟩

/-- The whole free face of the original cap, in the ORIGINAL open free face. -/
def capFreeFace {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (q : ℕ) :
    C(FreeFace q,OpenFreeFace n) :=
  ⟨fun x =>
    let y := cap sign k q (x.1,⟨x.2,sphere_subset_closedBall x.2.property⟩)
    (⟨y.1,mem_ball_zero_iff.mpr (cap_first_norm_lt sign k q _)⟩,
      ⟨y.2,mem_sphere_zero_iff_norm.mpr
        ((cap_free_boundary_iff sign k q _).mpr (mem_sphere_zero_iff_norm.mp x.2.property))⟩), by
    have hc : Continuous (fun x : FreeFace q =>
      cap sign k q (x.1,⟨x.2,sphere_subset_closedBall x.2.property⟩)) :=
      (cap sign k q).continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
    exact ((continuous_subtype_val.comp hc.fst).subtype_mk _).prodMk
      ((continuous_subtype_val.comp hc.snd).subtype_mk _)⟩

/-- No reparametrized or replacement cap is introduced by taking the free face. -/
theorem capFreeFace_value {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (q : ℕ) (x : FreeFace q) :
    freeFaceInclusion n (capFreeFace sign k q x) =
      cap sign k q (x.1,⟨x.2,sphere_subset_closedBall x.2.property⟩) := rfl

theorem isClosedEmbedding_capFreeFace {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (q : ℕ) : IsClosedEmbedding (capFreeFace sign k q) := by
  apply (capFreeFace sign k q).continuous.isClosedEmbedding
  intro x y he
  have hv := congrArg (freeFaceInclusion n) he
  rw [capFreeFace_value,capFreeFace_value] at hv
  have hc := (isClosedEmbedding_cap sign k q).injective hv
  exact Prod.ext (congrArg (fun z : CompactHandle q => z.1) hc)
    (Subtype.ext (congrArg (fun z : CompactHandle q => (z.2 : ℂ)) hc))


/-- The co-core disk uses the SAME actual cap and its original normal parameter. -/
def capCoCore {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (q : ℕ) :
    C(Disk,CompactHandle n) :=
  (cap sign k q).comp ⟨fun w =>
    (⟨0,mem_closedBall_zero_iff.mpr (by simpa using (FiniteKinkPorts.outerRadius_pos q).le)⟩,
      ⟨normalRadius • (w : ℂ), by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
          abs_of_pos (by norm_num [normalRadius] : 0 < normalRadius)]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property)
          (by norm_num [normalRadius])).trans_eq (mul_one _)⟩),
    continuous_const.prodMk ((continuous_subtype_val.const_smul normalRadius).subtype_mk _)⟩

/-- The original parent block avoids the entire cap co-core, not just its boundary. -/
theorem disjoint_block_capCoCore {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (q : ℕ) : Disjoint (range (block sign)) (range (capCoCore sign k q)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨w,hw⟩
  have hm : block sign p ∈ range (cap sign k q) := ⟨_,hw⟩
  obtain ⟨a,ha⟩ := (block_mem_cap_iff sign k q p).mp hm
  have he : cap sign k q
      (⟨0,mem_closedBall_zero_iff.mpr (by simpa using (FiniteKinkPorts.outerRadius_pos q).le)⟩,
        ⟨normalRadius • (w : ℂ), by
          rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
            abs_of_pos (by norm_num [normalRadius] : 0 < normalRadius)]
          exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property)
            (by norm_num [normalRadius])).trans_eq (mul_one _)⟩) =
      cap sign k q (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) :=
    hw.trans ((cap_trace sign k q a).trans (congrArg (block sign) ha)).symm
  have hi := (isClosedEmbedding_cap sign k q).injective he
  have hz := congrArg (fun x : CompactHandle q => ‖(x.1 : ℂ)‖) hi
  simp only [norm_zero] at hz
  exact (FiniteKinkPorts.outerRadius_pos q).ne'
    (hz.trans (mem_sphere_zero_iff_norm.mp a.1.property)).symm

/-- The unaltered finite signed core, in the SAME root handle as the co-core. -/
def parentCoreDisk {n : ℕ} (sign : Fin n → Bool) :
    C(FiniteKinkCore.SourceDisk n,CompactHandle n) :=
  (CassonDesignRealization.ArbitraryTree.block sign).comp (FiniteKinkCore.coreDisk sign)

theorem parentCoreDisk_boundary {n : ℕ} (sign : Fin n → Bool)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n)) :
    parentCoreDisk sign ⟨z,sphere_subset_closedBall z.property⟩ =
      (⟨z,sphere_subset_closedBall z.property⟩,GlobalPlumbingCore.normalZero) := by
  change block sign (FiniteKinkCore.coreDisk sign _) = _
  rw [FiniteKinkCore.core_outerCircle]
  rw [←FiniteCorrectedOuterMark.correctedMark_center,block_outer]

theorem disjoint_parentCoreDisk_capCoCore {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (q : ℕ) :
    Disjoint (range (parentCoreDisk sign)) (range (capCoCore sign k q)) := by
  apply (disjoint_block_capCoCore sign k q).mono_left
  rintro _ ⟨x,rfl⟩
  exact ⟨FiniteKinkCore.coreDisk sign x,rfl⟩


private theorem exists_small_normal_contraction
    {A B : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    {R r : ℝ} (hr : 0 < r)
    (F : C(A,closedBall (0 : ℂ) R × closedBall (0 : ℂ) r))
    (G : C(B,closedBall (0 : ℂ) R × closedBall (0 : ℂ) r))
    (hd : Disjoint (range F) (range G)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ a b, ((F a).1 : ℂ) ≠ ((G b).1 : ℂ) ∨
        (1-ε) • ((F a).2 : ℂ) ≠ ((G b).2 : ℂ) := by
  let d : A × B → ℝ := fun p =>
    ‖(((F p.1).1 : ℂ),((F p.1).2 : ℂ)) -
      (((G p.2).1 : ℂ),((G p.2).2 : ℂ))‖
  have hc : Continuous d :=
    ((((continuous_subtype_val.comp F.continuous.fst).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp F.continuous.snd).comp continuous_fst)).sub
      (((continuous_subtype_val.comp G.continuous.fst).comp continuous_snd).prodMk
        ((continuous_subtype_val.comp G.continuous.snd).comp continuous_snd))).norm
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set (A × B)).Nonempty)
    hc.continuousOn
  have hpos : 0 < d p := by
    apply norm_pos_iff.mpr
    intro he
    have hh : F p.1 = G p.2 := by
      have h := sub_eq_zero.mp he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h))
    exact disjoint_left.mp hd ⟨p.1,rfl⟩ ⟨p.2,hh.symm⟩
  let ε := min (1/2 : ℝ) (d p / (2*r))
  have hepos : 0 < ε := lt_min (by norm_num) (div_pos hpos (by positivity))
  have heone : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hedist : ε*r < d p := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right (1/2 : ℝ) (d p/(2*r))) hr.le
    have hhr : (d p / (2*r))*r = d p / 2 := by field_simp
    rw [hhr] at hh
    exact hh.trans_lt (by linarith)
  refine ⟨ε,hepos,heone,?_⟩
  intro a b
  by_contra hn
  push Not at hn
  have he : (((F a).1 : ℂ),((F a).2 : ℂ)) -
      (((G b).1 : ℂ),((G b).2 : ℂ)) = (0,ε • ((F a).2 : ℂ)) := by
    apply Prod.ext
    · exact sub_eq_zero.mpr hn.1
    · change ((F a).2 : ℂ) - ((G b).2 : ℂ) = _
      rw [←hn.2,sub_smul,one_smul]
      abel
  have hh : d (a,b) < d p := by
    change ‖_ - _‖ < _
    rw [he,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,
      Real.norm_eq_abs,abs_of_pos hepos]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (F a).2.property)
      hepos.le).trans_lt hedist
  exact (not_lt_of_ge (hp (mem_univ (a,b)))) hh

/-- A concrete disk in the ORIGINAL handle, with the complete retained boundary,
strict normal bound and disjoint from the SAME actual cap co-core. -/
theorem exists_separated_parent_disk {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (q : ℕ) :
    ∃ F : C(FiniteKinkCore.SourceDisk n,CompactHandle n),
      (∀ z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n),
        F ⟨z,sphere_subset_closedBall z.property⟩ =
          (⟨z,sphere_subset_closedBall z.property⟩,GlobalPlumbingCore.normalZero)) ∧
      (∀ z, ‖((F z).2 : ℂ)‖ < normalRadius) ∧
      Disjoint (range F) (range (capCoCore sign k q)) := by
  have : Nonempty (FiniteKinkCore.SourceDisk n) :=
    ⟨⟨0,mem_closedBall_zero_iff.mpr (by simpa using (FiniteKinkPorts.outerRadius_pos n).le)⟩⟩
  obtain ⟨ε,hε,hε1,hsep⟩ := exists_small_normal_contraction
    (by norm_num [normalRadius] : 0 < normalRadius)
    (parentCoreDisk sign) (capCoCore sign k q) (disjoint_parentCoreDisk_capCoCore sign k q)
  have hbound (z : FiniteKinkCore.SourceDisk n) :
      (1-ε) • ((parentCoreDisk sign z).2 : ℂ) ∈ closedBall (0 : ℂ) normalRadius := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hε1)]
    calc
      (1-ε)*‖((parentCoreDisk sign z).2 : ℂ)‖ ≤ (1-ε)*normalRadius :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (parentCoreDisk sign z).2.property)
          (sub_pos.mpr hε1).le
      _ ≤ normalRadius := by nlinarith [show (0 : ℝ) < normalRadius by norm_num [normalRadius]]
  let F : C(FiniteKinkCore.SourceDisk n,CompactHandle n) :=
    ⟨fun z => ((parentCoreDisk sign z).1,
      ⟨(1-ε) • ((parentCoreDisk sign z).2 : ℂ),hbound z⟩),
      (parentCoreDisk sign).continuous.fst.prodMk
        (((continuous_subtype_val.comp (parentCoreDisk sign).continuous.snd).const_smul (1-ε)).subtype_mk hbound)⟩
  refine ⟨F,?_,?_,?_⟩
  · intro z
    apply Prod.ext
    · change (parentCoreDisk sign _).1 = _
      rw [parentCoreDisk_boundary]
    · apply Subtype.ext
      change (1-ε) • ((parentCoreDisk sign _).2 : ℂ) = 0
      rw [parentCoreDisk_boundary]
      exact smul_zero _
  · intro z
    change ‖(1-ε) • ((parentCoreDisk sign z).2 : ℂ)‖ < normalRadius
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hε1)]
    calc
      _ ≤ (1-ε)*normalRadius := mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.mp (parentCoreDisk sign z).2.property) (sub_pos.mpr hε1).le
      _ < normalRadius := by nlinarith [show (0 : ℝ) < normalRadius by norm_num [normalRadius]]
  · rw [disjoint_left]
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    rcases hsep a b with hh | hh
    · exact hh (congrArg (fun z : CompactHandle n => (z.1 : ℂ)) hb).symm
    · exact hh (congrArg (fun z : CompactHandle n => (z.2 : ℂ)) hb).symm

end Poincare4D.CassonCapFreeBoundary
