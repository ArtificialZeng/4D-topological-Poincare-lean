import I3WMove2Exchange

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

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

/-! ## Continuous post-Move-2 disk replacement inside `cutBall` -/

theorem post_move2_continuous_patch {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (hB : IsOpen B) (C : BoundaryCutR2 S.geometry)
    (M : HalfExchange B N) (r : M.Result) (F : Disk 2 ≃ₜ Disk 2)
    {c : Disk 2} {R : ℝ} (hRpos : 0 < R)
    (hDSubBall : F '' closedBall c R ⊆ cutBall)
    (hSphereVopp : (S.geometry.disk C.i).read '' (F '' sphere c R) ⊆ oppSide r.tail M.mode)
    (M' : InteriorExchange B r.neat) (hm' : M'.mode = M.mode) (r' : M'.Result)
    {p₁ : W U} (H_p : C(unitInterval × CollarSphere, W U))
    (hHp0 : ∀ q, H_p (0, q) = (S.geometry.disk C.i).read (F (c + R • q.val)))
    (hHp1 : ∀ q, H_p (1, q) = p₁)
    (hHpMem : ∀ p, (if M.mode = .attach then H_p p ∈ r'.tail else H_p p ∈ (interior r'.tail)ᶜ) ∧ H_p p ∈ B) :
    ∃ h_cont : Disk 2 → W U,
      ContinuousOn h_cont cutDisk ∧
      EqOn h_cont (S.geometry.disk C.i).read (cutDisk \ F '' ball c R) ∧
      MapsTo h_cont (F '' closedBall c R) (oppSide r'.tail M.mode ∩ (B ∩ interiorStratum U)) := by
  classical
  let f := (S.geometry.disk C.i).read
  let V_side : Set (W U) := oppSide r'.tail M.mode ∩ (B ∩ interiorStratum U)
  have hNested' : Nested M.mode r.tail r'.tail := by simpa only [hm'] using r'.nested
  have hSphereSide : f '' (F '' sphere c R) ⊆ V_side := by
    rintro _ ⟨z, hz, rfl⟩
    have hzB : z ∈ cutBall := hDSubBall (image_mono sphere_subset_closedBall hz)
    exact ⟨oppSide_mono_of_nested hNested' (hSphereVopp ⟨z, hz, rfl⟩),
      (S.geometry.disk C.i).band (ball_subset_closedBall hzB),
      (S.geometry.inV C.i ((S.geometry.disk C.i).moving hzB)).2⟩
  let gS : C(CollarSphere, W U) :=
    ⟨fun q => f (F (c + R • q.val)),
     (H_p.continuous.comp (continuous_const.prodMk continuous_id)).congr fun q => hHp0 q⟩
  have hgsPt (q : CollarSphere) : F (c + R • q.val) ∈ F '' sphere c R :=
    ⟨c + R • q.val, by rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hRpos.le, mem_sphere_zero_iff_norm.mp q.property, mul_one], rfl⟩
  let isAtt : Bool := decide (M.mode = .attach)
  have hMode : M.mode = .attach ∨ M.mode = .subtract := by
    match M.mode with | .attach => exact Or.inl rfl | .subtract => exact Or.inr rfl
  have hgSSide (q : CollarSphere) : if isAtt then gS q ∈ interior r'.tail else gS q ∈ r'.tailᶜ := by
    have h1 := (hSphereSide ⟨_, hgsPt q, rfl⟩).1
    change if isAtt then f (F (c + R • q.val)) ∈ interior r'.tail else f (F (c + R • q.val)) ∈ r'.tailᶜ
    rcases hMode with hm | hm <;> simpa only [isAtt, hm, oppSide, reduceCtorEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] using h1
  have hgSInt (q : CollarSphere) : gS q ∈ interiorStratum U := (hSphereSide ⟨_, hgsPt q, rfl⟩).2.2
  have hHpBool (p : unitInterval × CollarSphere) :
      (if isAtt then H_p p ∈ r'.tail else H_p p ∈ (interior r'.tail)ᶜ) ∧ H_p p ∈ B := by
    rcases hMode with hm | hm <;> simpa only [isAtt, hm, reduceCtorEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] using hHpMem p
  obtain ⟨p₂, H', hH'0, hH'1, hH'Mem⟩ :=
    collar_push_nullhomotopy r'.neat hB isAtt hgSSide hgSInt H_p hHp0 hHp1 hHpBool
  have hH'Side (p : unitInterval × CollarSphere) : H' p ∈ V_side := by
    refine ⟨?_, (hH'Mem p).2⟩
    rcases hMode with hm | hm <;> simpa only [isAtt, hm, oppSide, reduceCtorEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] using (hH'Mem p).1
  let gSV : C(CollarSphere, V_side) := ⟨fun q => ⟨gS q, hH'0 q ▸ hH'Side (0, q)⟩, gS.continuous.subtype_mk _⟩
  let qBase : CollarSphere := ⟨WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]⟩
  let H'V : gSV.Homotopy (ContinuousMap.const CollarSphere ⟨p₂, hH'1 qBase ▸ hH'Side (1, qBase)⟩) :=
    { toFun := fun p => ⟨H' p, hH'Side p⟩, continuous_toFun := H'.continuous.subtype_mk _,
      map_zero_left := fun q => Subtype.ext (hH'0 q), map_one_left := fun q => Subtype.ext (hH'1 q) }
  obtain ⟨Φ, hΦ⟩ := fill_collar_sphere_of_homotopy H'V
  let D_p : Set (Disk 2) := F '' closedBall c R
  let U_p : Set (Disk 2) := F '' ball c R
  let h_cont : Disk 2 → W U := fun z =>
    if hz : F.symm z ∈ closedBall c R then
      (Φ ⟨R⁻¹ • (F.symm z - c), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
        have h1 : ‖F.symm z - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
        simpa [inv_mul_cancel₀ hRpos.ne'] using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hRpos.le)⟩).val
    else f z
  have hhEqOut (z : Disk 2) (hz : z ∉ D_p) : h_cont z = f z := by
    dsimp [h_cont]; rw [dif_neg fun h => hz ⟨F.symm z, h, F.apply_symm_apply z⟩]
  have hhEqSph (z : Disk 2) (hz : F.symm z ∈ sphere c R) : h_cont z = f z := by
    dsimp [h_cont]; rw [dif_pos (sphere_subset_closedBall hz)]
    have hN : ‖F.symm z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
    let q : CollarSphere := ⟨R⁻¹ • (F.symm z - c), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le), hN, inv_mul_cancel₀ hRpos.ne'])⟩
    have h1 := congrArg Subtype.val (hΦ q)
    change (Φ ⟨R⁻¹ • (F.symm z - c), _⟩).val = f (F (c + R • (R⁻¹ • (F.symm z - c)))) at h1
    rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul, add_sub_cancel, F.apply_symm_apply] at h1
    exact h1
  have hhEqDiff : EqOn h_cont f (cutDisk \ U_p) := fun z ⟨_, hzNotU⟩ => by
    by_cases hzD : z ∈ D_p
    · obtain ⟨w, hw, hFw⟩ := hzD
      have hwNotB : w ∉ ball c R := fun h => hzNotU ⟨w, h, hFw⟩
      have hwS : F.symm z ∈ sphere c R := by
        rw [← hFw, F.symm_apply_apply, mem_sphere]
        exact le_antisymm (mem_closedBall.mp hw) (le_of_not_gt fun h => hwNotB (mem_ball.mpr h))
      exact hhEqSph z hwS
    · exact hhEqOut z hzD
  have hhCont : ContinuousOn h_cont cutDisk := by
    let S₁ : Set (Disk 2) := cutDisk ∩ D_p
    let S₂ : Set (Disk 2) := cutDisk \ U_p
    have hS₁Cl : IsClosed S₁ := isClosed_closedBall.inter ((isCompact_closedBall c R).image F.continuous).isClosed
    have hS₂Cl : IsClosed S₂ := isClosed_closedBall.sdiff (F.isOpenMap _ isOpen_ball)
    have hOn1 : ContinuousOn h_cont S₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      let sc : S₁ → DGP.DiskDomain (Disk 2) := fun z => ⟨R⁻¹ • (F.symm z.val - c), by
        obtain ⟨w, hw, hFw⟩ := z.property.2
        rw [← hFw, F.symm_apply_apply, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
        have h1 : ‖w - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hw
        simpa [inv_mul_cancel₀ hRpos.ne'] using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hRpos.le)⟩
      have hsc : Continuous sc := Continuous.subtype_mk (by fun_prop) _
      exact (continuous_subtype_val.comp (Φ.continuous.comp hsc)).congr fun z => by
        obtain ⟨w, hw, hFw⟩ := z.property.2
        change (Φ (sc z)).val = h_cont z.val; dsimp [h_cont]; rw [dif_pos (by rw [← hFw, F.symm_apply_apply]; exact hw)]
    have hOn2 : ContinuousOn h_cont S₂ := ((S.geometry.disk C.i).smooth.continuousOn.mono sdiff_subset).congr hhEqDiff
    have hCov : S₁ ∪ S₂ = cutDisk := by
      ext z; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hU : z ∈ U_p
        · exact Or.inl ⟨h, image_mono ball_subset_closedBall hU⟩
        · exact Or.inr ⟨h, hU⟩
    rw [← hCov]; exact hOn1.union_of_isClosed hOn2 hS₁Cl hS₂Cl
  refine ⟨h_cont, hhCont, hhEqDiff, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  dsimp [h_cont]; rw [F.symm_apply_apply, dif_pos hw]; exact (Φ _).property

end Poincare4D.H1.Handle.I3W
