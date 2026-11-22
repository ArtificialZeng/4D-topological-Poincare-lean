import B7ParentBoundary
import Mathlib.Topology.MetricSpace.Thickening

/-! Expanded closed patches in the actual parent boundary, including a simultaneous choice. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Metric Topology
namespace Poincare4D.B7Parent
open FiniteBranchingPlumbingTower (LevelTree rootVertex rootVertex_unique)
open PlacementContractR3 (Stage blockIn rootMark)
open SmoothStageLead
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (normalRadius)

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m}
variable {r : ℝ}

/-- The actual depth-zero collar read with a real phase lift. -/
def zeroRead (C : SeamCollar B s) (p : ℝ × ℂ) : Stage Q m :=
  C.Γ ((p.1 : ℂ), p.2)

def closedImage (C : SeamCollar B s) (r : ℝ) : Set (Stage Q m) :=
  zeroRead C '' {p | ‖p.2‖ ≤ r}

def openImage (C : SeamCollar B s) (r : ℝ) : Set (Stage Q m) :=
  zeroRead C '' {p | ‖p.2‖ < r}

def closedPatch (C : SeamCollar B s) (r : ℝ) : Set (ParentBoundary s) :=
  boundaryIn s ⁻¹' closedImage C r

def openPatch (C : SeamCollar B s) (r : ℝ) : Set (ParentBoundary s) :=
  boundaryIn s ⁻¹' openImage C r

theorem zeroCoord_mem_model (C : SeamCollar B s) {t : ℝ} {z : ℂ} (hz : ‖z‖ < s.delta + C.ε) :
    ((t : ℂ), z) ∈ seamModel s.delta C.ε :=
  ⟨by simpa using C.ε_pos, hz, Or.inl (by simp)⟩

theorem continuousOn_zeroRead (C : SeamCollar B s) :
    ContinuousOn (zeroRead C) {p | ‖p.2‖ < s.delta + C.ε} := by
  exact (continuousOn_gamma C).comp
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun _ hp => zeroCoord_mem_model C hp)

theorem zeroRead_periodic (C : SeamCollar B s) {z : ℂ} (hz : ‖z‖ < s.delta + C.ε) :
    Function.Periodic (fun t : ℝ => zeroRead C (t, z)) 1 := by
  intro t
  have he : ((t + 1 : ℝ) : ℂ) = (t : ℂ) + 1 := by simp
  simpa only [zeroRead, he] using C.periodic ((t : ℂ), z) (zeroCoord_mem_model C hz)

private theorem zeroRead_fract (C : SeamCollar B s) {t : ℝ} {z : ℂ}
    (hz : ‖z‖ < s.delta + C.ε) :
    zeroRead C (Int.fract t, z) = zeroRead C (t, z) := by
  simpa only [Int.fract, mul_one] using
    (zeroRead_periodic C hz).sub_int_mul_eq (x := t) (Int.floor t)

theorem closedImage_subset_boundary (C : SeamCollar B s) (hr : r < s.delta + C.ε) :
    closedImage C r ⊆ range (boundaryIn s) := by
  rintro _ ⟨p, hp, rfl⟩
  exact (gamma_mem_parentBoundary_iff C (zeroCoord_mem_model C (hp.trans_lt hr))).2
    (Complex.ofReal_im _)

theorem image_closedPatch (C : SeamCollar B s) (hr : r < s.delta + C.ε) :
    boundaryIn s '' closedPatch C r = closedImage C r := by
  exact image_preimage_eq_of_subset (closedImage_subset_boundary C hr)

private def fundamental (r : ℝ) : Set (ℝ × ℂ) :=
  Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r

theorem closedImage_eq_fundamental (C : SeamCollar B s) (r : ℝ) (hr : r < s.delta + C.ε) :
    closedImage C r = zeroRead C '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨t, z⟩, hz, rfl⟩
    exact ⟨(Int.fract t, z),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.mpr hz⟩,
      zeroRead_fract C (hz.trans_lt hr)⟩
  · exact image_mono (fun _ hp => mem_closedBall_zero_iff.mp hp.2)

theorem isCompact_closedImage (C : SeamCollar B s) (hr : r < s.delta + C.ε) :
    IsCompact (closedImage C r) := by
  rw [closedImage_eq_fundamental C r hr]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    ((continuousOn_zeroRead C).mono fun _ hp => (mem_closedBall_zero_iff.mp hp.2).trans_lt hr)

theorem isCompact_closedPatch (C : SeamCollar B s) (hr : r < s.delta + C.ε) :
    IsCompact (closedPatch C r) :=
  (isEmbedding_boundaryIn s).isCompact_iff.2
    (image_closedPatch C hr ▸ isCompact_closedImage C hr)

private theorem isOpen_gamma_normalLT (C : SeamCollar B s) (r : ℝ) :
    IsOpen (C.Γ '' (seamModel s.delta C.ε ∩ {q | ‖q.2‖ < r})) := by
  let W (t : ℝ) := (fun q : ↑(seamModel s.delta C.ε ∩ phaseWindow t) => C.Γ q) ''
    {q | ‖q.val.2‖ < r}
  have he : C.Γ '' (seamModel s.delta C.ε ∩ {q | ‖q.2‖ < r}) = ⋃ t : ℝ, W t := by
    ext y; constructor
    · rintro ⟨q, ⟨hm, hz⟩, rfl⟩
      have hw : q ∈ phaseWindow q.1.re := by
        change |q.1.re - q.1.re| < 1 / 4
        norm_num
      exact mem_iUnion.mpr ⟨q.1.re, ⟨q, hm, hw⟩, hz, rfl⟩
    · intro hy
      obtain ⟨t, q, hq, rfl⟩ := mem_iUnion.mp hy
      exact ⟨q, ⟨q.property.1, hq⟩, rfl⟩
  rw [he]
  exact isOpen_iUnion fun t => (C.emb t).isOpenMap _
    (isOpen_lt ((continuous_snd.comp continuous_subtype_val).norm) continuous_const)

/-- The strict radial patch is open relative to the original parent block boundary. -/
theorem isOpen_openPatch (C : SeamCollar B s) (hr : r ≤ s.delta + C.ε) :
    IsOpen (openPatch C r) := by
  have he : openPatch C r = boundaryIn s ⁻¹'
      (C.Γ '' (seamModel s.delta C.ε ∩ {q | ‖q.2‖ < r})) := by
    ext b; constructor
    · rintro ⟨p, hp, he⟩
      exact ⟨((p.1 : ℂ), p.2), ⟨zeroCoord_mem_model C (hp.trans_le hr), hp⟩, he⟩
    · rintro ⟨q, ⟨hm, hz⟩, he⟩
      have ht := (gamma_mem_parentBoundary_iff C hm).1 ⟨b, he.symm⟩
      refine ⟨(q.1.re, q.2), hz, ?_⟩
      have hq : ((q.1.re : ℂ), q.2) = q :=
        Prod.ext (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans ht.symm)) rfl
      exact (congrArg C.Γ hq).trans he
  rw [he]
  exact (isOpen_gamma_normalLT C r).preimage (boundaryIn s).continuous

/-- Every original full mark has its prescribed zero-depth coordinates. -/
theorem exists_zeroRead_mark (C : SeamCollar B s) (a : FiniteKinkPorts.OuterTorus s.count) :
    ∃ t : ℝ, (t : loopCircle) = FiniteOuterCoordinates.circleCoordinate s.count a.1 ∧
      ‖(s.delta / normalRadius) • (a.2 : ℂ)‖ ≤ s.delta ∧
      zeroRead C (t, (s.delta / normalRadius) • (a.2 : ℂ)) = s.childMark a := by
  obtain ⟨t, ht⟩ := (QuotientAddGroup.mk_surjective (α := ℝ) (s := AddSubgroup.zmultiples (1 : ℝ)))
    (FiniteOuterCoordinates.circleCoordinate s.count a.1)
  change (t : loopCircle) = _ at ht
  have hδ := lt_trans C.ε_pos C.ε_lt
  have hn : 0 < normalRadius := by norm_num [normalRadius]
  let z := (s.delta / normalRadius) • (a.2 : ℂ)
  have hz : ‖z‖ ≤ s.delta := by
    change ‖(s.delta / normalRadius) • (a.2 : ℂ)‖ ≤ s.delta
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hn)]
    calc
      _ ≤ s.delta / normalRadius * normalRadius :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp a.2.property) (div_pos hδ hn).le
      _ = _ := div_mul_cancel₀ _ hn.ne'
  obtain ⟨b, hb, hbz, he⟩ := C.seam ((t : ℂ), z)
    (zeroCoord_mem_model C (hz.trans_lt (lt_add_of_pos_right _ C.ε_pos))) (Complex.ofReal_im t) hz
  have hba : b = a := by
    apply Prod.ext
    · rw [hb]
      change (FiniteOuterCoordinates.circleCoordinate s.count).symm (t : loopCircle) = a.1
      rw [ht, Homeomorph.symm_apply_apply]
    · apply Subtype.ext
      rw [hbz]
      change (normalRadius / s.delta) • ((s.delta / normalRadius) • (a.2 : ℂ)) = (a.2 : ℂ)
      rw [smul_smul, show normalRadius / s.delta * (s.delta / normalRadius) = 1 by
        field_simp, one_smul]
  exact ⟨t, ht, hz, he.trans (congrArg s.childMark hba)⟩

theorem closedImage_delta (C : SeamCollar B s) : closedImage C s.delta = closedSeam Q m s := by
  apply Subset.antisymm
  · rintro _ ⟨⟨t, z⟩, hz, rfl⟩
    obtain ⟨a, _, _, ha⟩ := C.seam ((t : ℂ), z)
      (zeroCoord_mem_model C (hz.trans_lt (lt_add_of_pos_right _ C.ε_pos)))
      (Complex.ofReal_im t) hz
    exact ⟨a, ha.symm⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨t, _, hz, he⟩ := exists_zeroRead_mark C a
    exact ⟨(t, (s.delta / normalRadius) • (a.2 : ℂ)), hz, he⟩

def negativeImage (s : SeamIndex Q m) : Set (Stage Q m) :=
  parentIn s '' PlacementContract.negativeFace (Q.sign s.d s.parent)

theorem isCompact_negativeImage (s : SeamIndex Q m) : IsCompact (negativeImage s) := by
  unfold negativeImage PlacementContract.negativeFace
  rw [← range_comp]
  exact isCompact_range ((parentIn s).continuous.comp
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).continuous)

theorem negativeImage_eq_rootMark (hs : s.d = 0) :
    negativeImage s = range (rootMark Q m) := by
  obtain ⟨d, hd, w⟩ := s
  change d = 0 at hs
  subst d
  change blockIn Q m 0 _ (Q.children 0 w).1 '' range
    (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (Q.children 0 w).1)) = _
  rw [rootVertex_unique Q (Q.children 0 w).1, ← range_comp]
  rfl

theorem closedSeam_disjoint_negativeImage (s : SeamIndex Q m) :
    Disjoint (closedSeam Q m s) (negativeImage s) := by
  rw [disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨p, hp, he⟩
  have hpa := (isEmbedding_parentIn s).injective (he.trans (parentIn_attach s a).symm)
  exact (attach_strict_positive s a).2 (hpa ▸ hp)

private theorem fundamental_subset_thickening {δ η e : ℝ} (hδ : 0 < δ) (he : 0 < e)
    (hηe : η < e) : fundamental (δ + η) ⊆ thickening e (fundamental δ) := by
  rintro ⟨t, z⟩ ⟨ht, hz⟩
  have hz' := mem_closedBall_zero_iff.mp hz
  by_cases hn : ‖z‖ ≤ δ
  · exact self_subset_thickening he _ ⟨ht, mem_closedBall_zero_iff.mpr hn⟩
  · have hp : 0 < ‖z‖ := hδ.trans (lt_of_not_ge hn)
    let v := (δ / ‖z‖) • z
    have hv : ‖v‖ = δ := by
      change ‖(δ / ‖z‖) • z‖ = δ
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hp), div_mul_cancel₀ _ hp.ne']
    have hd : dist z v = ‖z‖ - δ := by
      rw [dist_eq_norm]
      have heq : z - v = (1 - δ / ‖z‖) • z := by rw [sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using le_of_lt (lt_of_not_ge hn)))),
        sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    refine mem_thickening_iff.mpr ⟨(t, v), ⟨ht, mem_closedBall_zero_iff.mpr hv.le⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using he, by rw [hd]; linarith⟩

/-- Every open neighborhood of the full marked disk contains a literal radial enlargement. -/
theorem exists_expanded_in_open (C : SeamCollar B s) {U : Set (Stage Q m)}
    (ho : IsOpen U) (hU : closedSeam Q m s ⊆ U) :
    ∃ η : ℝ, 0 < η ∧ η < C.ε ∧ closedImage C (s.delta + η) ⊆ U := by
  let V := {p : ℝ × ℂ | ‖p.2‖ < s.delta + C.ε} ∩ zeroRead C ⁻¹' U
  have hv : IsOpen V := (continuousOn_zeroRead C).isOpen_inter_preimage
    (isOpen_lt continuous_snd.norm continuous_const) ho
  have hvK : fundamental s.delta ⊆ V := by
    rintro p ⟨_, hz⟩
    have hn := mem_closedBall_zero_iff.mp hz
    refine ⟨hn.trans_lt (lt_add_of_pos_right _ C.ε_pos), hU ?_⟩
    rw [← closedImage_delta C]
    exact ⟨p, hn, rfl⟩
  have hc : IsCompact (fundamental s.delta) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨e, he, heV⟩ := hc.exists_thickening_subset_open hv hvK
  let η := min (C.ε / 2) (e / 2)
  have hη : 0 < η := lt_min (by linarith [C.ε_pos]) (by linarith)
  have hηε : η < C.ε := (min_le_left _ _).trans_lt (by linarith [C.ε_pos])
  have hηe : η < e := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨η, hη, hηε, ?_⟩
  rw [closedImage_eq_fundamental C _ (show s.delta + η < s.delta + C.ε by linarith)]
  rintro _ ⟨p, hp, rfl⟩
  exact (heV (fundamental_subset_thickening (lt_trans C.ε_pos C.ε_lt) he hηe hp)).2

/-- A compact radial patch, including extra space around the entire original marked disk,
lies in the strict positive face and away from the preserved negative face. -/
theorem exists_expanded_parentPatch (C : SeamCollar B s) :
    ∃ η : ℝ, 0 < η ∧ η < C.ε ∧
      IsCompact (closedPatch C (s.delta + η)) ∧ IsOpen (openPatch C (s.delta + η)) ∧
      closedPatch C s.delta ⊆ openPatch C (s.delta + η) ∧
      ∀ x ∈ closedPatch C (s.delta + η),
        (x : ParentBlock s) ∈ PlacementContract.positiveFace (Q.sign s.d s.parent) \
          PlacementContract.negativeFace (Q.sign s.d s.parent) := by
  obtain ⟨η, hp, hε, havo⟩ := exists_expanded_in_open C
    (isCompact_negativeImage s).isClosed.isOpen_compl
    (by
      intro x hx hn
      exact disjoint_left.mp (closedSeam_disjoint_negativeImage s) hx hn)
  have hr : s.delta + η < s.delta + C.ε := by linarith
  refine ⟨η, hp, hε, isCompact_closedPatch C hr, isOpen_openPatch C hr.le, ?_, ?_⟩
  · rintro x ⟨p, hz, h⟩
    exact ⟨p, hz.trans_lt (lt_add_of_pos_right _ hp), h⟩
  · intro x hx
    have hn : x.val ∉ PlacementContract.negativeFace (Q.sign s.d s.parent) :=
      fun hn => havo hx ⟨x.val, hn, rfl⟩
    exact ⟨subset_closure ⟨x.property, hn⟩, hn⟩

abbrev RootSeam (Q : LevelTree) (m : ℕ) := {s : SeamIndex Q m // s.d = 0}

/-- Simultaneous radial enlargements at all the actual root seams, with disjoint closed
supports on the same original parent boundary and away from the global attaching mark. -/
theorem exists_simultaneous_expanded_parentPatches
    (C : ∀ i : RootSeam Q m, SeamCollar B i.val) :
    ∃ η : RootSeam Q m → ℝ,
      (∀ i, 0 < η i ∧ η i < (C i).ε ∧
        Disjoint (closedImage (C i) (i.val.delta + η i)) (range (rootMark Q m)) ∧
        IsCompact (closedPatch (C i) (i.val.delta + η i)) ∧
        IsOpen (openPatch (C i) (i.val.delta + η i)) ∧
        closedPatch (C i) i.val.delta ⊆ openPatch (C i) (i.val.delta + η i)) ∧
      Pairwise (fun i j : RootSeam Q m =>
        Disjoint (closedImage (C i) (i.val.delta + η i)) (closedImage (C j) (j.val.delta + η j))) := by
  classical
  let K (i : RootSeam Q m) := closedSeam Q m i.val
  have hK (i : RootSeam Q m) : IsCompact (K i) := by
    change IsCompact (closedSeam Q m i.val)
    rw [← closedImage_delta (C i)]
    exact isCompact_closedImage (C i) (lt_add_of_pos_right _ (C i).ε_pos)
  have hsep (i j : RootSeam Q m) (hne : i ≠ j) : SeparatedNhds (K i) (K j) :=
    SeparatedNhds.of_isCompact_isCompact (hK i) (hK j)
      (SSLeafCarrier.disjoint_closedSeam Q m _ _ (fun h => hne (Subtype.ext h)))
  choose U V hU hV hKU hKV hd using hsep
  let N (i : RootSeam Q m) :=
    (⋂ j : {j : RootSeam Q m // i ≠ j}, U i j.val j.property) ∩
      (⋂ j : {j : RootSeam Q m // j ≠ i}, V j.val i j.property)
  have hN (i : RootSeam Q m) : IsOpen (N i) :=
    (isOpen_iInter_of_finite fun (j : {j : RootSeam Q m // i ≠ j}) => hU i j.val j.property).inter
      (isOpen_iInter_of_finite fun (j : {j : RootSeam Q m // j ≠ i}) => hV j.val i j.property)
  have hKN (i : RootSeam Q m) : K i ⊆ N i := by
    intro x hx
    exact ⟨mem_iInter.mpr fun j => hKU i j.val j.property hx,
      mem_iInter.mpr fun j => hKV j.val i j.property hx⟩
  have hNd : Pairwise (fun i j => Disjoint (N i) (N j)) := by
    intro i j hn
    exact (hd i j hn).mono
      (inter_subset_left.trans (iInter_subset _ ⟨j, hn⟩))
      (inter_subset_right.trans (iInter_subset _ ⟨i, hn⟩))
  have hlocal (i : RootSeam Q m) :
      ∃ η : ℝ, 0 < η ∧ η < (C i).ε ∧
        closedImage (C i) (i.val.delta + η) ⊆ N i ∩ (range (rootMark Q m))ᶜ := by
    apply exists_expanded_in_open (C i)
    · refine (hN i).inter ?_
      rw [← negativeImage_eq_rootMark (s := i.val) i.property]
      exact (isCompact_negativeImage i.val).isClosed.isOpen_compl
    · intro x hx
      refine ⟨hKN i hx, ?_⟩
      rw [← negativeImage_eq_rootMark (s := i.val) i.property]
      exact fun hn => disjoint_left.mp (closedSeam_disjoint_negativeImage i.val) hx hn
  choose η hη hε hηN using hlocal
  refine ⟨η, ?_, fun i j hne => (hNd hne).mono
    ((hηN i).trans inter_subset_left) ((hηN j).trans inter_subset_left)⟩
  intro i
  have hr : i.val.delta + η i < i.val.delta + (C i).ε := by linarith [hε i]
  refine ⟨hη i, hε i, disjoint_left.mpr (fun _ hx => (hηN i hx).2),
    isCompact_closedPatch (C i) hr, isOpen_openPatch (C i) hr.le, ?_⟩
  rintro x ⟨p, hnorm, hx⟩
  exact ⟨p, hnorm.trans_lt (lt_add_of_pos_right _ (hη i)), hx⟩

end Poincare4D.B7Parent
