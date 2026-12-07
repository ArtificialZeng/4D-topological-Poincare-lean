import Poincare4DModern.Outer.BKKPR20_Step3_Collar_NonVacuity5D
import Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalStep3Bridge5D

/-! Explicit local Whitney disc and Clifford sphere for the singleton Euclidean
collar. This is a non-vacuity test of the local geometry, not of a global
geometric-dual package (which cannot exist in Euclidean space). -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

lemma collarNv_φ_eq (k : Unit) : collarNvSystem.φ k = id := rfl

lemma collarNv_KW_eq :
    collarNvSystem.K_W =
      (Set.range collarNvBelt.core ∪ Set.range collarNvAtt.core) ∪
      whitneyModelOuterOpen := by
  ext x
  simp only [SmoothOuterCollarSystem.K_W, mem_union, mem_iUnion, collarNv_φ_eq,
    Set.image_id]
  constructor
  · rintro ((⟨i, hi⟩) | ⟨k, hk⟩)
    · cases i with
      | inl i => exact Or.inl (Or.inl hi)
      | inr i => exact Or.inl (Or.inr hi)
    · exact Or.inr hk
  · rintro ((hB | hA) | hO)
    · exact Or.inl ⟨Sum.inl (), hB⟩
    · exact Or.inl ⟨Sum.inr (), hA⟩
    · exact Or.inr ⟨(), hO⟩

/-- The genuine embedded framed disc filling the single explicit collar. -/
def collarNvDisc : CInfFramedDisc (collarNvSystem.b_int ()) where
  framing := ⟨whitneyInnerParam, continuous_whitneyInnerParam⟩
  agrees_boundary := fun _ => rfl
  disjoint_K := by
    change Disjoint (Set.range whitneyInnerParam) collarNvSystem.K_W
    rw [collarNv_KW_eq]
    refine Set.disjoint_union_right.mpr ⟨collarNv_inner_disjoint, ?_⟩
    rw [whitneyInnerParam_range_eq]
    apply Set.disjoint_left.mpr
    intro x hx ho
    exact (not_lt_of_ge hx.2) ho.2
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem,
    fun _ _ _ _ h => whitneyInnerParam_injective h⟩
  extMap := whitneyInnerExt
  contMDiff_extMap := contDiff_whitneyInnerExt.contMDiff
  extMap_eq := whitneyInnerExt_handle

lemma collarNvDisc_core (u : ClosedD2) :
    collarNvDisc.core u = whitneyInnerParam (u, ⟨0, mem_closedBall_self zero_le_one⟩) :=
  rfl

lemma collarNvDisc_bij (p : StandardHandle) :
    Function.Bijective (fderiv ℝ
      (chartAt Euc4 (collarNvDisc.extMap (handleToEuc4 p)) ∘ collarNvDisc.extMap)
      (handleToEuc4 p)) := by
  change Function.Bijective (fderiv ℝ whitneyInnerExt (handleToEuc4 p))
  exact bijective_fderiv_whitneyInnerExt (handleToEuc4 p)

lemma collarNvDisc_inj : Function.Injective collarNvDisc.framing :=
  whitneyInnerParam_injective

/-- An explicit singleton collar disc with nonsingular derivative and no
self-intersections, and an embedded regular Clifford sphere with the prescribed
polar-zone obstacle avoidance and unique core hit in the middle belt. -/
theorem whitneyDiscClifford_euc4_nonvacuous :
    ∃ (d : CInfFramedDisc (collarNvSystem.b_int ()))
      (L : AnnularCInfFramedSphere Euc4 ∅),
      Function.Injective d.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (d.extMap (handleToEuc4 p)) ∘ d.extMap)
          (handleToEuc4 p))) ∧
      Function.Injective L.framing ∧
      (∀ (w : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (L.framing (w, v)) ∘ annularSphereLocalFramedMap4D L w)
            (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      Set.range L.framing ⊆ whitneyModelBigCollar ∧
      (∀ (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 →
        L.framing (w, v) ∉ collarNvSystem.K_W) ∧
      Disjoint (Set.range L.framing) (Set.range (collarNvSystem.b_int ()).map) ∧
      (∃ (u₀ : ClosedD2) (w₀ : SphereS2), |w₀.1 2| < 3 / 4 ∧
        ∀ u w, d.core u = L.core w ↔ u = u₀ ∧ w = w₀) := by
  classical
  have hη : (0 : ℝ) < 1 / 4096 := by norm_num
  have hη' : (1 / 4096 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨m, hm, hcol, hB⟩ := exists_exp_thinSuperEllipsoid_disjoint_outerCollar hη hη'
  let S := thinSuperEllipsoidSphere4D m (1 / 4096) hm hη hη'
  let L0 := S.toAnnular
  let L := L0.rotZ90.rotX90
  have hraw_bij : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (L0.framing (w,v)) ∘ annularSphereLocalFramedMap4D L0 w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))) := by
    intro w v
    change Function.Bijective (fderiv ℝ (sphereLocalFramedMap4D S w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))
    exact bijective_fderiv_thinSuperEllipsoid_framing hm hη hη' w v
  have hLbij := L0.rotZ90.rotX90_bijective_fderiv (L0.rotZ90_bijective_fderiv hraw_bij)
  have hrot : ∀ w : SphereS2, (rotZ90SphereS2 (rotX90SphereS2 w)).1 0 = -w.1 2 := by
    intro w
    simp [rotZ90SphereS2, rotX90SphereS2, rotZ90Euc3CLE, rotX90Euc3CLE]
  have hLrange : Set.range L.framing = Set.range S.framing := by
    rw [show L = L0.rotZ90.rotX90 from rfl,
      AnnularCInfFramedSphere.rotX90_range_framing,
      AnnularCInfFramedSphere.rotZ90_range_framing]
    rfl
  have hbig_sub_thick : whitneyModelBigCollar ⊆ whitneyModelOuterThickOpen := by
    rw [← whitneyBigCollarTubeParam_image_Q3Closed_one]
    exact (Set.image_mono (Set.prod_mono Subset.rfl fun y hy =>
      lt_of_le_of_lt (show q3Gauge y ≤ 1 from hy) (by norm_num))).trans
      whitneyBigCollarTubeParam_image_open_subset_outerThickOpen
  have hLbig : Set.range L.framing ⊆ whitneyModelBigCollar := fun x hx => by
    rw [hLrange] at hx
    exact thinBox_1_4096_subset_bigCollar
      (thinSuperEllipsoidSphere4D_subset_thinBox hm hη hη' hx)
  refine ⟨collarNvDisc, L, collarNvDisc_inj, collarNvDisc_bij, ?_, hLbij, hLbig, ?_, ?_, ?_⟩
  · intro a b h
    have he : S.framing (rotZ90SphereS2 (rotX90SphereS2 a.1),a.2) =
        S.framing (rotZ90SphereS2 (rotX90SphereS2 b.1),b.2) := h
    have he' := thinSuperEllipsoidSphere4D_framing_inj hm hη hη' he
    have hsnd := congrArg (fun q : SphereS2 × ClosedD2 => q.2) he'
    have hfst := congrArg (fun q : SphereS2 × ClosedD2 => q.1) he'
    exact Prod.ext (rotX90SphereS2.injective (rotZ90SphereS2.injective hfst)) hsnd
  · intro w v hw h
    let w' := rotZ90SphereS2 (rotX90SphereS2 w)
    have he : L.framing (w,v) = S.framing (w',v) := rfl
    have hth := hbig_sub_thick (hLbig ⟨(w,v),rfl⟩)
    rw [collarNv_KW_eq] at h
    rcases h with (hBmem | hAmem) | hO
    · have hh : L.framing (w,v) ∈ collarNvSystem.φ () ''
          {z ∈ whitneyModelOuterThickOpen | z 1 = 1 ∧ z 2 = 0} := by
        rw [← collarNvSystem.φ_B_thick ()]
        exact ⟨hBmem, ⟨L.framing (w,v),hth,rfl⟩⟩
      obtain ⟨z,⟨_,hz1,hz2⟩,hze⟩ := hh
      change z = L.framing (w,v) at hze
      have hz : S.framing (w',v) ∈ {z : Euc4 | z 1 = 1 ∧ z 2 = 0} := by
        rw [← he, ← hze]
        exact ⟨hz1,hz2⟩
      exact Set.disjoint_left.mp hB ⟨(w',v),rfl⟩ hz
    · have hh : L.framing (w,v) ∈ collarNvSystem.φ () ''
          {z ∈ whitneyModelOuterThickOpen | z 1 = 2 - 2 * z 0 ^ 2 ∧ z 3 = 0} := by
        rw [← collarNvSystem.φ_A_thick ()]
        exact ⟨hAmem, ⟨L.framing (w,v),hth,rfl⟩⟩
      obtain ⟨z,⟨_,hz1,hz3⟩,hze⟩ := hh
      change z = L.framing (w,v) at hze
      rw [hze,he] at hz1 hz3
      have hc := thinSuperEllipsoid_arch_abs_x0_gt_7_8 hm hz1 hz3
      change 7 / 8 < |w'.1 0| at hc
      rw [show w'.1 0 = -w.1 2 from hrot w, abs_neg] at hc
      linarith
    · exact Set.disjoint_left.mp hcol ⟨(w',v),he.symm⟩ ⟨hO.1,hO.2.le⟩
  · rw [hLrange]
    apply Set.disjoint_left.mpr
    rintro x hx ⟨q,hq⟩
    change whitneyInnerParam q.1 = x at hq
    exact Set.disjoint_left.mp hcol hx (hq ▸ whitneyInnerParam_mem_outerCollar_of_attaching q)
  · let u₀ : ClosedD2 := ⟨WithLp.toLp 2 ![0, 1 - 4 * (1 / 4096 : ℝ)], by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
      rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (by norm_num)]
      norm_num⟩
    let w₀ : SphereS2 := rotX90SphereS2.symm (rotZ90SphereS2.symm northPoleS2)
    have hw₀ : rotZ90SphereS2 (rotX90SphereS2 w₀) = northPoleS2 := by simp [w₀]
    have hw₀z : w₀.1 2 = 0 := by
      have h := hrot w₀
      rw [hw₀] at h
      have h0 : northPoleS2.1 0 = 0 := rfl
      linarith
    refine ⟨u₀,w₀,by rw [hw₀z,abs_zero]; norm_num,?_⟩
    intro u w
    change whitneyInnerParam (u,⟨0,mem_closedBall_self zero_le_one⟩) =
      S.core (rotZ90SphereS2 (rotX90SphereS2 w)) ↔ u = u₀ ∧ w = w₀
    rw [eq_comm, thinSuperEllipsoidSphere4D_inter_innerDisc_unique hm hη hη']
    constructor
    · rintro ⟨hw,hu⟩
      exact ⟨hu, rotX90SphereS2.injective (rotZ90SphereS2.injective (hw.trans hw₀.symm))⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨hw₀,rfl⟩

#print axioms collarNvDisc
#print axioms whitneyDiscClifford_euc4_nonvacuous

end Poincare4DModern.Outer
