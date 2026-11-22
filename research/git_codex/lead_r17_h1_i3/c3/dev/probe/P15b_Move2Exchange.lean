import I3WArcCancel
import I3WMove2Circle
import I3WSignedSite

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

/-! ## Complete Move 2 isolated interior exchange and post-Move-2 tracks -/

private theorem site_k2_facts {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S' : HandleSiteR2 X N mode) (hk : S'.k = 2) (hp : S'.placement = .interior)
    (f_full : Disk 2 → W U)
    (hCoreEq : ∀ z : Disk 2, S'.core (cast (congrArg Disk hk.symm) z) = f_full z) :
    Continuous f_full ∧ S'.disk = f_full '' closedBall (0 : Disk 2) 1 := by
  rcases S' with ⟨k, h1, h2, pl, core, hSm, hInj, hImm, hStr, hAtt, hSide, hTr, hFTr⟩
  dsimp only at hk hp hCoreEq
  subst hk; subst hp
  refine ⟨hSm.continuous.congr hCoreEq, ?_⟩
  ext x; simp only [HandleSiteR2.disk, coreDom, mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hCoreEq z).symm⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hCoreEq z⟩

theorem isolated_move2_exchange {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (hB : IsOpen B) (hFX : frontier X ⊆ B)
    (C : BoundaryCutR2 S.geometry) (M : HalfExchange B N)
    (hFlat : M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d)
    (hClB : closure M.window ⊆ B)
    (hOther : ∀ j, j ≠ C.i → Disjoint ((S.geometry.disk j).read '' cutDisk) (closure M.window))
    (r : M.Result) (F : Disk 2 ≃ₜ Disk 2)
    (hFC : F '' cutCircle = range C.edge ∪ range C.curved)
    (hFD : F '' cutDisk = C.carrier)
    (hUp : F '' {z | z ∈ cutCircle ∧ 0 ≤ z.ofLp 1} = range C.edge)
    (hLo : F '' {z | z ∈ cutCircle ∧ z.ofLp 1 ≤ 0} = range C.curved)
    {c : Disk 2} {R : ℝ}
    (hSurvFr : (S.geometry.disk C.i).read '' (cutDisk \ F '' ball c R) ∩ frontier r.tail =
      (S.geometry.disk C.i).read '' (diskFrontierPreimage N (S.geometry.disk C.i).read \ range C.curved))
    (H_shift : C(unitInterval × CollarSphere, W U))
    (hShift0 : ∀ q, H_shift (0, q) = (S.geometry.disk C.i).read (F (c + R • q.val)))
    (hShift1 : ∀ q, H_shift (1, q) = (S.geometry.disk C.i).read (F q.val))
    (hShiftMem : ∀ p, H_shift p ∈ (oppSide r.tail M.mode ∪ frontier X) ∩ B) :
    ∃ (M' : InteriorExchange B r.neat) (hm' : M'.mode = M.mode),
      closure M'.window ⊆ B ∩ interiorStratum U ∧
      (∀ j, j ≠ C.i → Disjoint ((S.geometry.disk j).read '' cutDisk) (closure M'.window)) ∧
      Disjoint ((S.geometry.disk C.i).read '' (cutDisk \ F '' ball c R)) (closure M'.window) ∧
      (∀ r' : M'.Result,
        (∀ (hm : M.mode = .attach) (A : HalfArcAttachment X M.site.disk M.side),
          ArcHomotopicIntoOld A
            ((by simpa only [hm, Nested] using r.nested : X ⊆ r.tail).trans
              (by simpa only [hm', hm, Nested] using r'.nested : r.tail ⊆ r'.tail))
            (((by simpa only [hm, CoreDone] using r.core_done 0 : M.site.disk ⊆ interior r.tail).trans
              interior_subset).trans (by simpa only [hm', hm, Nested] using r'.nested : r.tail ⊆ r'.tail))) ∧
        ∃ (p₁ : W U) (H_p : C(unitInterval × CollarSphere, W U)),
          (∀ q, H_p (0, q) = (S.geometry.disk C.i).read (F (c + R • q.val))) ∧
          (∀ q, H_p (1, q) = p₁) ∧
          (∀ p, (if M.mode = .attach then H_p p ∈ r'.tail else H_p p ∈ (interior r'.tail)ᶜ) ∧ H_p p ∈ B)) := by
  classical
  obtain ⟨G, hGDisjO, hGDisjS, ⟨H_toG, hToG0, hToG1, hToGMem⟩, ⟨p₀, H_null, hNull0, hNull1, hNullMem⟩⟩ :=
    move2_avoiding_circle S hB hFX C M hFlat hClB hOther r F hFC hFD hSurvFr
  let K_avoid : Set (W U) :=
    (⋃ j : {j : Fin S.geometry.presentation.count // j ≠ C.i}, (S.geometry.disk j.val).read '' cutDisk) ∪
    ((S.geometry.disk C.i).read '' (cutDisk \ F '' ball c R))
  have hKavoidComp : IsCompact K_avoid := by
    refine (isCompact_iUnion fun j : {j : Fin S.geometry.presentation.count // j ≠ C.i} =>
      (isCompact_closedBall (0 : Disk 2) 1).image_of_continuousOn
        (S.geometry.disk j.val).smooth.continuousOn).union ?_
    exact ((isCompact_closedBall (0 : Disk 2) 1).diff (F.isOpenMap _ isOpen_ball)).image_of_continuousOn
      ((S.geometry.disk C.i).smooth.continuousOn.mono sdiff_subset)
  have hGSubOpen : G.germ.read '' sphere (0 : Disk 2) 1 ⊆ (B ∩ interiorStratum U) \ K_avoid := by
    rintro x hx
    have hxR : x ∈ range (Subtype.val ∘ G.read) := G.germ_image ▸ hx
    obtain ⟨t, rfl⟩ := hxR
    refine ⟨⟨G.band t, by rw [I3Middle.physical_interior_native (U := U)]; exact (G.read t).property⟩, ?_⟩
    rintro (hO | hS)
    · obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.mp hO
      exact disjoint_left.mp (hGDisjO j hj) (mem_range_self t) hxj
    · exact disjoint_left.mp hGDisjS (mem_range_self t) hS
  let O_rad : Set (W U) := (B ∩ interiorStratum U) \ K_avoid
  have hOradOpen : IsOpen O_rad := (hB.inter DGP.interior_open).sdiff hKavoidComp.isClosed
  have hMode : M.mode = .attach ∨ M.mode = .subtract := by
    match M.mode with | .attach => exact Or.inl rfl | .subtract => exact Or.inr rfl
  have hNullCl : ∀ p, (if M.mode = .subtract then H_null p ∈ r.tail else H_null p ∈ (interior r.tail)ᶜ) ∧ H_null p ∈ B := by
    intro p; have h1 := hNullMem p
    rcases hMode with hm | hm <;> simpa only [hm, coreSideClosed, reduceCtorEq, ↓reduceIte, mem_inter_iff] using h1
  obtain ⟨Q, hQG, hQOrad⟩ := signed_collar_seed r.neat hB M.mode G hOradOpen sdiff_subset hGSubOpen H_null hNull0 hNull1 hNullCl
  let e : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr
  let other : Fin S.geometry.presentation.count → ℂ → W U := fun j => (S.geometry.disk j).read ∘ e
  have hOtherSm (j : Fin S.geometry.presentation.count) :
      ContMDiffOn 𝓘(ℝ, ℂ) nativeModel ∞ (other j) (closedBall (0 : ℂ) 1) :=
    (S.geometry.disk j).smooth.comp (DGP.iso_smooth e).contMDiffOn
      (fun z hz => by change e z ∈ cutDisk; rwa [mem_closedBall_zero_iff, e.norm_map, ← mem_closedBall_zero_iff])
  obtain ⟨f_full, S', hk, hp, hDiskB, hCoreEq, hBoundaryQ, r', _, _, hShellO, hAvoidO⟩ :=
    interiorSite_avoiding_disks Q hOradOpen hQOrad other hOtherSm
  obtain ⟨hfCont, hDiskEq⟩ := site_k2_facts S' hk hp f_full hCoreEq
  have hDiskDisj : Disjoint S'.disk K_avoid := by
    rw [hDiskEq, disjoint_left]
    rintro _ ⟨z2, hz2, rfl⟩ hxK
    by_cases hzr : r' ≤ ‖z2‖
    · exact (hShellO z2 hzr (mem_closedBall_zero_iff.mp hz2)).2 hxK
    · have hle : ‖z2‖ ≤ r' := le_of_not_ge hzr
      rcases hxK with hO | hS
      · obtain ⟨⟨j, _⟩, ⟨w, hwD, hEqW⟩⟩ := mem_iUnion.mp hO
        exact hAvoidO j z2 hle (e.symm w)
          (by rwa [mem_closedBall_zero_iff, e.symm.norm_map, ← mem_closedBall_zero_iff])
          (by change f_full z2 = (S.geometry.disk j).read (e (e.symm w)); rw [e.apply_symm_apply]; exact hEqW.symm)
      · obtain ⟨w, hw, hEqW⟩ := hS
        exact hAvoidO C.i z2 hle (e.symm w)
          (by rw [mem_closedBall_zero_iff, e.symm.norm_map]; exact mem_closedBall_zero_iff.mp hw.1)
          (by change f_full z2 = (S.geometry.disk C.i).read (e (e.symm w)); rw [e.apply_symm_apply]; exact hEqW.symm)
  have hDiskComp : IsCompact S'.disk := hDiskEq ▸ (isCompact_closedBall (0 : Disk 2) 1).image hfCont
  have hDiskInOpen : S'.disk ⊆ (B ∩ interiorStratum U) \ K_avoid := fun x hx =>
    ⟨⟨hDiskB hx, (by simpa only [HandleSiteR2.disk, CoreStratum, hp] using S'.in_stratum : S'.disk ⊆ interiorStratum U) hx⟩,
      fun hk' => disjoint_left.mp hDiskDisj hx hk'⟩
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let _ : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O', hO', hDO', hClO', _⟩ :=
    exists_open_between_and_isCompact_closure hDiskComp hOradOpen hDiskInOpen
  let M' : InteriorExchange B r.neat :=
    { mode := M.mode, site := S', index := hk, placement := hp,
      window := O', open_window := hO', disk_in := hDO',
      band_in := subset_closure.trans (hClO'.trans (sdiff_subset.trans inter_subset_left)) }
  refine ⟨M', rfl, hClO'.trans sdiff_subset,
    fun j hj => disjoint_left.mpr fun x hxj hxO => (hClO' hxO).2 (Or.inl (mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩)),
    disjoint_left.mpr fun x hxS hxO => (hClO' hxO).2 (Or.inr hxS), fun r' => ?_⟩
  let gF : C(CollarSphere, W U) := ⟨fun q => (S.geometry.disk C.i).read (F q.val),
    (H_toG.continuous.comp (continuous_const.prodMk continuous_id)).congr (fun q => hToG0 q)⟩
  let gG : C(CollarSphere, W U) := ⟨fun q => G.germ.read q.val,
    (H_toG.continuous.comp (continuous_const.prodMk continuous_id)).congr (fun q => hToG1 q)⟩
  let H_fToG : gF.Homotopy gG :=
    { toFun := H_toG, continuous_toFun := H_toG.continuous, map_zero_left := hToG0, map_one_left := hToG1 }
  let H_radCore : gG.Homotopy (ContinuousMap.const CollarSphere (f_full 0)) :=
    { toFun := fun p => f_full ((1 - (p.1 : ℝ)) • p.2.val)
      continuous_toFun := hfCont.comp (by fun_prop)
      map_zero_left := fun q => by
        change f_full ((1 - (0 : ℝ)) • q.val) = G.germ.read q.val
        rw [sub_zero, one_smul]; exact (hBoundaryQ q).trans (hQG q)
      map_one_left := fun q => by
        change f_full ((1 - (1 : ℝ)) • q.val) = f_full 0; rw [sub_self, zero_smul] }
  have hRadInDisk (p : unitInterval × CollarSphere) : f_full ((1 - (p.1 : ℝ)) • p.2.val) ∈ M'.site.disk := by
    have hz : (1 - (p.1 : ℝ)) • p.2.val ∈ closedBall (0 : Disk 2) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr p.1.property.2),
        mem_sphere_zero_iff_norm.mp p.2.property, mul_one]; linarith [p.1.property.1]
    exact hDiskEq.symm ▸ ⟨_, hz, rfl⟩
  have hM'm : M'.mode = M.mode := rfl
  let H_fillF := H_fToG.trans H_radCore
  constructor
  · intro hm A
    have hInR' (p : unitInterval × CollarSphere) : H_fillF p ∈ r'.tail := by
      rw [ContinuousMap.Homotopy.trans_apply]; by_cases ht : (p.1 : ℝ) ≤ 1 / 2
      · rw [dif_pos ht]
        have hSub : r.tail ⊆ r'.tail := by simpa only [hM'm, hm, Nested] using r'.nested
        have h1 := (hToGMem (⟨2 * (p.1 : ℝ), by constructor <;> linarith [p.1.property.1]⟩, p.2)).1
        simp only [trace, hm] at h1
        exact hSub h1.1
      · rw [dif_neg ht]
        exact interior_subset ((by simpa only [hM'm, hm, CoreDone] using r'.core_done 0 : M'.site.disk ⊆ interior r'.tail) (hRadInDisk _))
    let gFR : C(CollarSphere, r'.tail) :=
      ⟨fun q => ⟨gF q, H_fillF.apply_zero q ▸ hInR' (0, q)⟩, gF.continuous.subtype_mk _⟩
    let q0 : CollarSphere := ⟨WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0), by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
    have hf0 : f_full 0 ∈ r'.tail := by have h := hInR' (1, q0); rwa [H_fillF.apply_one q0] at h
    let H_R' : gFR.Homotopy (ContinuousMap.const CollarSphere ⟨f_full 0, hf0⟩) :=
      { toFun := fun p => ⟨H_fillF p, hInR' p⟩, continuous_toFun := H_fillF.continuous.subtype_mk _,
        map_zero_left := fun q => Subtype.ext (H_fillF.apply_zero q),
        map_one_left := fun q => Subtype.ext (H_fillF.apply_one q) }
    obtain ⟨Φ, hΦ⟩ := fill_collar_sphere_of_homotopy H_R'
    exact arc_cancelled_of_circle_filling C M hFlat hm A F hUp hLo _ _ Φ
      (fun q => by simpa only [gFR, gF, ContinuousMap.coe_mk] using congrArg Subtype.val (hΦ q))
  · let gS : C(CollarSphere, W U) := ⟨fun q => (S.geometry.disk C.i).read (F (c + R • q.val)),
      (H_shift.continuous.comp (continuous_const.prodMk continuous_id)).congr (fun q => hShift0 q)⟩
    let H_sh : gS.Homotopy gF :=
      { toFun := H_shift, continuous_toFun := H_shift.continuous, map_zero_left := hShift0, map_one_left := hShift1 }
    let H_p := H_sh.trans H_fillF
    refine ⟨f_full 0, H_p.toContinuousMap, H_p.apply_zero, H_p.apply_one, fun p => ?_⟩
    change (if M.mode = .attach then H_p p ∈ r'.tail else H_p p ∈ (interior r'.tail)ᶜ) ∧ H_p p ∈ B
    rw [ContinuousMap.Homotopy.trans_apply]; by_cases ht1 : (p.1 : ℝ) ≤ 1 / 2
    · rw [dif_pos ht1]
      let p1 : unitInterval × CollarSphere := (⟨2 * (p.1 : ℝ), by constructor <;> linarith [p.1.property.1]⟩, p.2)
      change (if M.mode = .attach then H_shift p1 ∈ r'.tail else H_shift p1 ∈ (interior r'.tail)ᶜ) ∧ H_shift p1 ∈ B
      have hS := hShiftMem p1
      refine ⟨?_, hS.2⟩
      rcases hMode with hm | hm
      · simp only [hm, ↓reduceIte]
        rcases hS.1 with hOpp | hFrX
        · exact (by simpa only [hM'm, hm, Nested] using r'.nested : r.tail ⊆ r'.tail)
            (interior_subset (by simpa only [hm, oppSide] using hOpp))
        · exact ((by simpa only [hm, Nested] using r.nested : X ⊆ r.tail).trans
            (by simpa only [hM'm, hm, Nested] using r'.nested)) ((neat_isClosed N).frontier_subset hFrX)
      · simp only [hm, reduceCtorEq, ↓reduceIte]
        rcases hS.1 with hOpp | hFrX
        · exact fun hI => (by simpa only [hm, oppSide, mem_compl_iff] using hOpp : H_shift p1 ∉ r.tail)
            ((by simpa only [hM'm, hm, Nested] using r'.nested : r'.tail ⊆ r.tail) (interior_subset hI))
        · exact fun hI => hFrX.2 (interior_mono ((by simpa only [hM'm, hm, Nested] using r'.nested : r'.tail ⊆ r.tail).trans
            (by simpa only [hm, Nested] using r.nested : r.tail ⊆ X)) hI)
    · rw [dif_neg ht1]
      let p2 : unitInterval × CollarSphere := (⟨2 * (p.1 : ℝ) - 1, by constructor <;> linarith [p.1.property.2]⟩, p.2)
      change (if M.mode = .attach then H_fillF p2 ∈ r'.tail else H_fillF p2 ∈ (interior r'.tail)ᶜ) ∧ H_fillF p2 ∈ B
      rw [ContinuousMap.Homotopy.trans_apply]; by_cases ht2 : (p2.1 : ℝ) ≤ 1 / 2
      · rw [dif_pos ht2]
        let p3 : unitInterval × CollarSphere := (⟨2 * (p2.1 : ℝ), by constructor <;> linarith [p2.1.property.1]⟩, p.2)
        have hT := hToGMem p3
        refine ⟨?_, hT.2⟩
        rcases hMode with hm | hm
        · simp only [hm, ↓reduceIte]
          have h1 : H_toG p3 ∈ r.tail \ interior X := by simpa only [trace, hm] using hT.1
          exact (by simpa only [hM'm, hm, Nested] using r'.nested : r.tail ⊆ r'.tail) h1.1
        · simp only [hm, reduceCtorEq, ↓reduceIte]
          have h1 : H_toG p3 ∈ X \ interior r.tail := by simpa only [trace, hm] using hT.1
          exact fun hI => h1.2 (interior_mono (by simpa only [hM'm, hm, Nested] using r'.nested) hI)
      · rw [dif_neg ht2]
        let p4 : unitInterval × CollarSphere := (⟨2 * (p2.1 : ℝ) - 1, by constructor <;> linarith [p2.1.property.2]⟩, p.2)
        have hD := hRadInDisk p4
        refine ⟨?_, hDiskB hD⟩
        rcases hMode with hm | hm
        · simp only [hm, ↓reduceIte]
          exact interior_subset ((by simpa only [hM'm, hm, CoreDone] using r'.core_done 0 : M'.site.disk ⊆ interior r'.tail) hD)
        · simp only [hm, reduceCtorEq, ↓reduceIte]
          exact fun hI => (disjoint_left.mp (by simpa only [hM'm, hm, CoreDone] using r'.core_done 0) hD) (interior_subset hI)

end Poincare4D.H1.Handle.I3W
