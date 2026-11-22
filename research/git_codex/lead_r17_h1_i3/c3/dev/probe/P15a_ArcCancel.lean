import I3WSharpMove1
import I3VTwoMoveAttachHelper

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan Schoenflies
open NativeComparisonTransport I3C I3U I3V I5X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Move 2 isolated interior exchange, attach arc cancellation, and post-Move-2 null-homotopy -/

private theorem closedBall_paths_homotopic {a b : DGP.DiskDomain (Disk 2)} (p q : Path a b) :
    p.Homotopic q := by
  refine ⟨{
    toFun := fun z => ⟨(1 - (z.1 : ℝ)) • (p z.2).val + (z.1 : ℝ) • (q z.2).val,
      convex_closedBall (0 : Disk 2) 1 (p z.2).property (q z.2).property
        (sub_nonneg.mpr z.1.property.2) z.1.property.1 (by ring)⟩
    continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (p.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (q.continuous.comp continuous_snd)))).subtype_mk _
    map_zero_left := fun t => Subtype.ext (by simp)
    map_one_left := fun t => Subtype.ext (by simp)
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · apply Subtype.ext; change (1 - (s : ℝ)) • (p 0).val + (s : ℝ) • (q 0).val = (p 0).val
        rw [p.source, q.source]; module
      · apply Subtype.ext; change (1 - (s : ℝ)) • (p 1).val + (s : ℝ) • (q 1).val = (p 1).val
        rw [p.target, q.target]; module }⟩

/-- Derive `ArcHomotopicIntoOld A` in `.attach` mode from a continuous filling of `f ∘ F|_{cutCircle}`
inside `r'.tail`. -/
theorem arc_cancelled_of_circle_filling {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) (M : HalfExchange B N)
    (hFlat : M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d)
    (hm : M.mode = .attach) (A : HalfArcAttachment X M.site.disk M.side)
    (F : Disk 2 ≃ₜ Disk 2)
    (hUp : F '' {z | z ∈ cutCircle ∧ 0 ≤ z.ofLp 1} = range C.edge)
    (hLo : F '' {z | z ∈ cutCircle ∧ z.ofLp 1 ≤ 0} = range C.curved)
    {Y : Set (W U)} (hXY : X ⊆ Y) (hDY : M.site.disk ⊆ Y)
    (Φ : C(DGP.DiskDomain (Disk 2), Y))
    (hΦ : ∀ q : CollarSphere, (Φ ⟨q.val, sphere_subset_closedBall q.property⟩).val = (E.disk C.i).read (F q.val)) :
    ArcHomotopicIntoOld A hXY hDY := by
  let f := (E.disk C.i).read
  let uUp (t : unitInterval) : DGP.DiskDomain (Disk 2) :=
    ⟨WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -Real.cos (Real.pi * (t : ℝ)) else Real.sin (Real.pi * (t : ℝ))),
     by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
      rw [Real.cos_sq_add_sin_sq]; norm_num⟩
  let uLo (t : unitInterval) : DGP.DiskDomain (Disk 2) :=
    ⟨WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -Real.cos (Real.pi * (t : ℝ)) else -Real.sin (Real.pi * (t : ℝ))),
     by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
      rw [Real.cos_sq_add_sin_sq]; norm_num⟩
  have huUpCont : Continuous uUp := by
    refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_) _
    refine continuous_pi fun i => ?_; fin_cases i
    · exact (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)).neg
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
  have huLoCont : Continuous uLo := by
    refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_) _
    refine continuous_pi fun i => ?_; fin_cases i
    · exact (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)).neg
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)).neg
  have huUpS (t : unitInterval) : (uUp t).val ∈ cutCircle := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [uUp, Fin.sum_univ_two]
    rw [Real.cos_sq_add_sin_sq]; norm_num
  have huLoS (t : unitInterval) : (uLo t).val ∈ cutCircle := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [uLo, Fin.sum_univ_two]
    rw [Real.cos_sq_add_sin_sq]; norm_num
  have hSinNN (t : unitInterval) : 0 ≤ Real.sin (Real.pi * (t : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.property.2)
  have hUpInD (t : unitInterval) : (Φ (uUp t)).val ∈ M.site.disk := by
    have h1 := hΦ ⟨(uUp t).val, huUpS t⟩
    have h2 : F (uUp t).val ∈ range C.edge := hUp ▸ ⟨(uUp t).val, ⟨huUpS t, by simpa [uUp] using hSinNN t⟩, rfl⟩
    obtain ⟨v, hv⟩ := h2
    rw [h1, hFlat]; exact ⟨v.val, v.property, (C.edge_read v).symm.trans (congrArg f hv)⟩
  have hLoInX (t : unitInterval) : (Φ (uLo t)).val ∈ X := by
    have h1 := hΦ ⟨(uLo t).val, huLoS t⟩
    have h2 : F (uLo t).val ∈ range C.curved := hLo ▸ ⟨(uLo t).val, ⟨huLoS t, by simpa [uLo] using hSinNN t⟩, rfl⟩
    obtain ⟨s, hs⟩ := h2
    have hFr : f (F (uLo t).val) ∈ frontier X := by rw [← hs, neat_frontier_eq N]; exact (C.curved_level s).2
    rw [h1]; exact (neat_isClosed N).frontier_subset hFr
  have hEnd0 : uUp 0 = uLo 0 := by
    apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [uUp, uLo]
  have hEnd1 : uUp 1 = uLo 1 := by
    apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i <;> simp [uUp, uLo]
  have hNe01 : (Φ (uUp 0)).val ≠ (Φ (uUp 1)).val := by
    rw [hΦ ⟨(uUp 0).val, huUpS 0⟩, hΦ ⟨(uUp 1).val, huUpS 1⟩]
    intro hEq
    have hF01 := F.injective ((E.disk C.i).injOn
      (sphere_subset_closedBall (by
        obtain ⟨v, hv⟩ : F (uUp 0).val ∈ range C.edge := hUp ▸ ⟨(uUp 0).val, ⟨huUpS 0, by simp [uUp]⟩, rfl⟩
        exact hv ▸ C.edge_on_circle v))
      (sphere_subset_closedBall (by
        obtain ⟨v, hv⟩ : F (uUp 1).val ∈ range C.edge := hUp ▸ ⟨(uUp 1).val, ⟨huUpS 1, by simp [uUp]⟩, rfl⟩
        exact hv ▸ C.edge_on_circle v)) hEq)
    have h0 := congrArg (fun z : Disk 2 => z.ofLp 0) hF01
    simp [uUp] at h0; linarith
  have hEndInX (t : unitInterval) (ht : t = 0 ∨ t = 1) : (Φ (uUp t)).val ∈ X := by
    rcases ht with rfl | rfl
    · rw [hEnd0]; exact hLoInX 0
    · rw [hEnd1]; exact hLoInX 1
  -- Both `(Φ (uUp 0)).val` and `(Φ (uUp 1)).val` are distinct points of `M.site.disk ∩ X`, hence `{A.left, A.right}`!
  have hEndMatch (t : unitInterval) (ht : t = 0 ∨ t = 1) :
      (Φ (uUp t)).val = A.left.val ∨ (Φ (uUp t)).val = A.right.val := by
    let u := A.chart.symm ⟨(Φ (uUp t)).val, hUpInD t⟩
    have huEq : (A.chart u).val = (Φ (uUp t)).val := congrArg Subtype.val (A.chart.apply_symm_apply _)
    rcases (A.endpoints u).mp (huEq.symm ▸ hEndInX t ht) with rfl | rfl
    · exact Or.inl huEq.symm
    · exact Or.inr huEq.symm
  let pUp : Path (uUp 0) (uUp 1) := ⟨⟨uUp, huUpCont⟩, rfl, rfl⟩
  let pLo : Path (uUp 0) (uUp 1) := ⟨⟨uLo, huLoCont⟩, hEnd0.symm, hEnd1.symm⟩
  have hHomDisk : pUp.Homotopic pLo := closedBall_paths_homotopic pUp pLo
  have hHomY : (pUp.map Φ.continuous).Homotopic (pLo.map Φ.continuous) := hHomDisk.map Φ.continuous
  let α : Path (inc X Y hXY A.left) (inc X Y hXY A.right) :=
    ⟨⟨fun t => ⟨(A.chart t).val, hDY (A.chart t).property⟩,
      (continuous_subtype_val.comp A.chart.continuous).subtype_mk _⟩, rfl, rfl⟩
  rcases hEndMatch 0 (Or.inl rfl) with h0L | h0R
  · have h1R : (Φ (uUp 1)).val = A.right.val :=
      (hEndMatch 1 (Or.inr rfl)).resolve_left fun h1L => hNe01 (h0L.trans h1L.symm)
    let qUpD : Path (A.chart 0) (A.chart 1) :=
      ⟨⟨fun t => ⟨(Φ (uUp t)).val, hUpInD t⟩, (continuous_subtype_val.comp (Φ.continuous.comp huUpCont)).subtype_mk _⟩,
        Subtype.ext h0L, Subtype.ext h1R⟩
    let qA : Path (A.chart 0) (A.chart 1) := ⟨⟨A.chart, A.chart.continuous⟩, rfl, rfl⟩
    have hArcD : qA.Homotopic qUpD := halfArc_paths_homotopic A qA qUpD
    let γ : Path A.left A.right :=
      ⟨⟨fun t => ⟨(Φ (uLo t)).val, hLoInX t⟩, (continuous_subtype_val.comp (Φ.continuous.comp huLoCont)).subtype_mk _⟩,
        Subtype.ext (by rw [← hEnd0]; exact h0L), Subtype.ext (by rw [← hEnd1]; exact h1R)⟩
    refine ⟨γ, ?_⟩
    have hStep1 : α.Homotopic (qUpD.map (inc M.site.disk Y hDY).continuous) :=
      (hArcD.map (inc M.site.disk Y hDY).continuous).cast (Path.ext fun _ => rfl) (Path.ext fun _ => rfl)
    have hStep2 : (qUpD.map (inc M.site.disk Y hDY).continuous).Homotopic
        (γ.map (inc X Y hXY).continuous) :=
      hHomY.cast (Path.ext fun _ => rfl) (Path.ext fun _ => rfl)
    exact hStep1.trans hStep2
  · have h1L : (Φ (uUp 1)).val = A.left.val :=
      (hEndMatch 1 (Or.inr rfl)).resolve_right fun h1R => hNe01 (h0R.trans h1R.symm)
    let qUpD : Path (A.chart 0) (A.chart 1) :=
      ⟨⟨fun t => ⟨(Φ (uUp (unitInterval.symm t))).val, hUpInD _⟩,
        (continuous_subtype_val.comp (Φ.continuous.comp (huUpCont.comp unitInterval.continuous_symm))).subtype_mk _⟩,
        Subtype.ext (by simpa using h1L), Subtype.ext (by simpa using h0R)⟩
    let qA : Path (A.chart 0) (A.chart 1) := ⟨⟨A.chart, A.chart.continuous⟩, rfl, rfl⟩
    have hArcD : qA.Homotopic qUpD := halfArc_paths_homotopic A qA qUpD
    let γ : Path A.left A.right :=
      ⟨⟨fun t => ⟨(Φ (uLo (unitInterval.symm t))).val, hLoInX _⟩,
        (continuous_subtype_val.comp (Φ.continuous.comp (huLoCont.comp unitInterval.continuous_symm))).subtype_mk _⟩,
        Subtype.ext (by simp [← hEnd1, h1L]), Subtype.ext (by simp [← hEnd0, h0R])⟩
    refine ⟨γ, ?_⟩
    have hStep1 : α.Homotopic (qUpD.map (inc M.site.disk Y hDY).continuous) :=
      (hArcD.map (inc M.site.disk Y hDY).continuous).cast (Path.ext fun _ => rfl) (Path.ext fun _ => rfl)
    have hHomS : (pUp.symm.map Φ.continuous).Homotopic (pLo.symm.map Φ.continuous) :=
      (closedBall_paths_homotopic pUp.symm pLo.symm).map Φ.continuous
    have hStep2 : (qUpD.map (inc M.site.disk Y hDY).continuous).Homotopic
        (γ.map (inc X Y hXY).continuous) :=
      hHomS.cast (Path.ext fun _ => rfl) (Path.ext fun _ => rfl)
    exact hStep1.trans hStep2

end Poincare4D.H1.Handle.I3W
