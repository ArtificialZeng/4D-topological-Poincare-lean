import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.ActualProperEquivalence
import Submission.P4D.Poincare4D.Freedman.Proper.CappedMaps

noncomputable section

/-! Select a real open chart ball of the actual puncture, disjoint from its
compact core. The round-two maps and the core-supported inverse homotopy
preserve the cap exactly; this supplies the deleted-face control for W. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCobordism
open Set Metric Topology DifferentialGeometry.Topology
open ProperCoreExtension ProperRecognition
open scoped ContinuousMap
universe u

abbrev capCenter : Euclidean4 := EuclideanSpace.single 0 3
abbrev ModelBall : Set Euclidean4 := ball capCenter 1

theorem norm_capCenter : ‖capCenter‖ = 3 := by simp [capCenter]

theorem modelBall_outside {y : Euclidean4} (hy : y ∈ ModelBall) : 1 < ‖y‖ := by
  have hb : dist y capCenter < 1 := hy
  have ht := dist_triangle capCenter y (0 : Euclidean4)
  rw [dist_zero_right, norm_capCenter, dist_zero_right, dist_comm capCenter y] at ht
  linarith

theorem modelClosedBall_outside {y : Euclidean4} (hy : y ∈ closedBall capCenter 1) : 1 < ‖y‖ := by
  have hb : dist y capCenter ≤ 1 := hy
  have ht := dist_triangle capCenter y (0 : Euclidean4)
  rw [dist_zero_right, norm_capCenter, dist_zero_right, dist_comm capCenter y] at ht
  linarith

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

/-- The same proved extension as round two, retaining its essential
core-image formula for the capped-cylinder application. -/
theorem controlled_puncture_homotopy (h : M ≃ₕ Sphere4)
    (d : Disk 4 → M) (hd : isChartDisk d)
    (f : C(Core d, Disk 4)) (g : C(Disk 4, Core d))
    (L : (g.comp f).HomotopyRel (ContinuousMap.id (Core d))
      (range (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding)))
    (F : C(Puncture d, Euclidean4)) (G : C(Euclidean4, Puncture d))
    (hcore : ∀ x : Core d, G (F (coreInPuncture d x)) = coreInPuncture d (g (f x)))
    (htail : ∀ x : Tail d, G (F x.val) = x.val) :
    ∃ H : (G.comp F).Homotopy (ContinuousMap.id (Puncture d)), IsProperMap H ∧
      (∀ s (x : Core d), (H (s, coreInPuncture d x)).val ∈ Core d) ∧
      (∀ s (x : Tail d), H (s, x.val) = x.val) := by
  have hb : ∀ t b, L (t, PunctureCoreRetraction.diskSphereInOutside d
      hd.isClosedEmbedding b) =
        PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b :=
    fun t b => L.eq_snd t (mem_range_self b)
  obtain ⟨E, hp, hc, ht⟩ := exists_proper_extension_family h d hd L.toContinuousMap hb
  have hzero : ∀ x, E (0, x) = G (F x) := by
    intro x
    by_cases hx : x.val ∈ Core d
    · let c : Core d := ⟨x.val, hx⟩
      have he : coreInPuncture d c = x := Subtype.ext rfl
      calc E (0, x) = E (0, coreInPuncture d c) := congrArg (fun y => E (0, y)) he.symm
           _ = coreInPuncture d (L (0, c)) := hc 0 c
           _ = coreInPuncture d (g (f c)) := congrArg (coreInPuncture d) (L.apply_zero c)
           _ = G (F x) := (hcore c).symm.trans (congrArg (fun y => G (F y)) he)
    · have ha : x.val ∈ range d := image_subset_range _ _ (not_not.mp hx)
      exact (ht 0 x ha).trans (htail ⟨x, ha⟩).symm
  have hone : ∀ x, E (1, x) = x := by
    intro x
    by_cases hx : x.val ∈ Core d
    · let c : Core d := ⟨x.val, hx⟩
      have he : coreInPuncture d c = x := Subtype.ext rfl
      calc E (1, x) = E (1, coreInPuncture d c) := congrArg (fun y => E (1, y)) he.symm
           _ = coreInPuncture d (L (1, c)) := hc 1 c
           _ = coreInPuncture d c := congrArg (coreInPuncture d) (L.apply_one c)
           _ = x := he
    · exact ht 1 x (image_subset_range _ _ (not_not.mp hx))
  refine ⟨{toContinuousMap := E, map_zero_left := hzero, map_one_left := hone}, hp, ?_, ?_⟩
  · intro s x
    change (E (s, coreInPuncture d x)).val ∈ Core d
    rw [hc]
    exact (L (s, x)).property
  · intro s x
    exact ht s x.val x.property

/-- A genuine open chart ball in the original puncture, with exact
cap-preimage control for both maps and the full inverse homotopy. -/
theorem exists_actual_cap_control (h : M ≃ₕ Sphere4) (p : M) :
    ∃ (U : Set ({p}ᶜ : Set M)) (F : C(({p}ᶜ : Set M), Euclidean4))
      (G : C(Euclidean4, ({p}ᶜ : Set M)))
      (H : (G.comp F).Homotopy (ContinuousMap.id ({p}ᶜ : Set M))),
      IsOpen U ∧ IsProperMap F ∧ IsProperMap G ∧ IsProperMap H ∧
      (∀ x, x ∈ U ↔ F x ∈ ModelBall) ∧
      (∀ y, y ∈ ModelBall ↔ G y ∈ U) ∧
      (∀ s x, x ∈ U ↔ H (s, x) ∈ U) ∧
      (∀ x ∈ U, G (F x) = x) ∧ (∀ y ∈ ModelBall, F (G y) = y) ∧
      (∀ y ∈ closedBall capCenter 1, F (G y) = y) ∧
      ∃ φ : OpenPartialHomeomorph ({p}ᶜ : Set M) Euclidean4,
        φ.source = U ∧ φ.target = ModelBall := by
  obtain ⟨d, hd, hp, ⟨e⟩⟩ := CoreRelativeHomotopy.exists_actual_core_equivUnder h p
  subst p
  obtain ⟨F, G, hF, hG, hFc, hFt, hGc, hGt, hcc, hct, hcb, hce⟩ :=
    exists_proper_cross_maps h d hd e.toFun e.invFun e.map_toBase_apply e.map_fromBase_apply
  obtain ⟨H, hH, hHc, hHt⟩ := controlled_puncture_homotopy h d hd e.toFun e.invFun e.leftInv F G hcc hct
  let U : Set (Puncture d) := F ⁻¹' ModelBall
  have hUc (x : Puncture d) (hx : x.val ∈ Core d) : x ∉ U := by
    intro hu
    have hn := modelBall_outside hu
    have he : coreInPuncture d ⟨x.val, hx⟩ = x := Subtype.ext rfl
    rw [← he, hFc] at hn
    exact (not_lt_of_ge (mem_closedBall_zero_iff.mp (e.toFun ⟨x.val, hx⟩).property)) hn
  have hGU (y : Euclidean4) : y ∈ ModelBall ↔ G y ∈ U := by
    change y ∈ ModelBall ↔ F (G y) ∈ ModelBall
    by_cases hy : ‖y‖ ≤ 1
    · have hfg : ‖F (G y)‖ ≤ 1 := by
        rw [hcb ⟨y, mem_closedBall_zero_iff.mpr hy⟩]
        exact mem_closedBall_zero_iff.mp (e.toFun (e.invFun ⟨y, mem_closedBall_zero_iff.mpr hy⟩)).property
      exact iff_of_false (fun hv => (not_lt_of_ge hy) (modelBall_outside hv))
        (fun hv => (not_lt_of_ge hfg) (modelBall_outside hv))
    · rw [hce ⟨y, (le_of_not_ge hy)⟩]
  have hHU (s : unitInterval) (x : Puncture d) : x ∈ U ↔ H (s, x) ∈ U := by
    by_cases hx : x.val ∈ Core d
    · have he : coreInPuncture d ⟨x.val, hx⟩ = x := Subtype.ext rfl
      have hcx : (H (s, x)).val ∈ Core d := he ▸ hHc s ⟨x.val, hx⟩
      exact iff_of_false (hUc x hx) (hUc _ hcx)
    · have ht : x ∈ Tail d := image_subset_range _ _ (not_not.mp hx)
      rw [hHt s ⟨x, ht⟩]
  have hGF (x : Puncture d) (hx : x ∈ U) : G (F x) = x := by
    have hc : x.val ∉ Core d := fun h => hUc x h hx
    exact hct ⟨x, image_subset_range _ _ (not_not.mp hc)⟩
  have hFG (y : Euclidean4) (hy : y ∈ ModelBall) : F (G y) = y :=
    hce ⟨y, (modelBall_outside hy).le⟩
  let φ : OpenPartialHomeomorph (Puncture d) Euclidean4 := {
    toFun := F
    invFun := G
    source := U
    target := ModelBall
    map_source' := fun _ hx => hx
    map_target' := fun y hy => (hGU y).mp hy
    left_inv' := hGF
    right_inv' := hFG
    continuousOn_toFun := F.continuous.continuousOn
    continuousOn_invFun := G.continuous.continuousOn
    open_source := isOpen_ball.preimage F.continuous
    open_target := isOpen_ball }
  exact ⟨U, F, G, H, isOpen_ball.preimage F.continuous, hF, hG, hH,
    fun _ => Iff.rfl, hGU, hHU, hGF, hFG,
    (fun y hy => hce ⟨y,(modelClosedBall_outside hy).le⟩), φ, rfl, rfl⟩

/-- Affine normalization of the selected genuine chart ball. -/
def capShift : Euclidean4 ≃ₜ Euclidean4 := Homeomorph.addRight (-capCenter)

theorem capShift_mem (x : Euclidean4) : x ∈ ModelBall ↔ capShift x ∈ UnitCap Euclidean4 := by
  simp only [ModelBall, UnitCap, mem_ball, dist_zero_right]
  change dist x capCenter < 1 ↔ ‖x + -capCenter‖ < 1
  rw [dist_eq_norm, sub_eq_add_neg]

/-- Normalize the actual cap to the standard unit cap, preserving all exact
cap-preimage identities and the whole proper inverse homotopy. -/
theorem exists_actual_unitcap_control (h : M ≃ₕ Sphere4) (p : M) :
    ∃ (U : Set ({p}ᶜ : Set M)) (F : C(({p}ᶜ : Set M), Euclidean4))
      (G : C(Euclidean4, ({p}ᶜ : Set M)))
      (H : (G.comp F).Homotopy (ContinuousMap.id ({p}ᶜ : Set M))),
      IsOpen U ∧ IsProperMap F ∧ IsProperMap G ∧ IsProperMap H ∧
      (∀ x, x ∈ U ↔ F x ∈ UnitCap Euclidean4) ∧
      (∀ y, y ∈ UnitCap Euclidean4 ↔ G y ∈ U) ∧
      (∀ s x, x ∈ U ↔ H (s, x) ∈ U) ∧
      (∀ x ∈ U, G (F x) = x) ∧ (∀ y ∈ UnitCap Euclidean4, F (G y) = y) ∧
      ∃ b : Disk 4 → ({p}ᶜ : Set M), IsClosedEmbedding b ∧ b '' diskInterior 4 = U ∧
      ∃ φ : OpenPartialHomeomorph ({p}ᶜ : Set M) Euclidean4,
        φ.source = U ∧ φ.target = UnitCap Euclidean4 := by
  obtain ⟨U,F,G,H,hU,hF,hG,hH,hFU,hGU,hHU,hGF,hFG,hFGc,_⟩ := exists_actual_cap_control h p
  let F' : C(({p}ᶜ : Set M), Euclidean4) := ⟨fun x => capShift (F x), capShift.continuous.comp F.continuous⟩
  let G' : C(Euclidean4, ({p}ᶜ : Set M)) := ⟨fun y => G (capShift.symm y), G.continuous.comp capShift.symm.continuous⟩
  have he : G'.comp F' = G.comp F := by
    apply ContinuousMap.ext
    intro x
    exact congrArg G (capShift.symm_apply_apply (F x))
  let H' := H.cast he.symm rfl
  have hFU' (x : ({p}ᶜ : Set M)) : x ∈ U ↔ F' x ∈ UnitCap Euclidean4 :=
    (hFU x).trans (capShift_mem (F x))
  have hGU' (y : Euclidean4) : y ∈ UnitCap Euclidean4 ↔ G' y ∈ U := by
    have ht : capShift.symm y ∈ ModelBall ↔ y ∈ UnitCap Euclidean4 := by
      simpa only [Homeomorph.apply_symm_apply] using capShift_mem (capShift.symm y)
    exact ht.symm.trans (hGU _)
  have hGF' (x : ({p}ᶜ : Set M)) (hx : x ∈ U) : G' (F' x) = x :=
    (congrArg (fun k : C(({p}ᶜ : Set M), ({p}ᶜ : Set M)) => k x) he).trans (hGF x hx)
  have hFG' (y : Euclidean4) (hy : y ∈ UnitCap Euclidean4) : F' (G' y) = y := by
    change capShift (F (G (capShift.symm y))) = y
    rw [hFG _ ((capShift_mem _).mpr (by simpa using hy)), capShift.apply_symm_apply]
  have hFGc' (y : Euclidean4) (hy : y ∈ closedBall (0 : Euclidean4) 1) : F' (G' y) = y := by
    change capShift (F (G (capShift.symm y))) = y
    have hx : capShift.symm y ∈ closedBall capCenter 1 := by
      change dist (y - -capCenter) capCenter ≤ 1
      simpa [dist_eq_norm] using (mem_closedBall_zero_iff.mp hy)
    rw [hFGc _ hx,capShift.apply_symm_apply]
  let b : Disk 4 → ({p}ᶜ : Set M) := fun v => G' v.val
  have hbcont : Continuous b := G'.continuous.comp continuous_subtype_val
  have hb : IsClosedEmbedding b := hbcont.isClosedEmbedding (by
    intro v w hvw
    apply Subtype.ext
    exact (hFGc' v.val v.property).symm.trans ((congrArg F' hvw).trans (hFGc' w.val w.property)))
  have hbU : b '' diskInterior 4 = U := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (hGU' v.val).mp (mem_ball_zero_iff.mpr (mem_diskInterior.mp hv))
    · intro hx
      have hv : F' x ∈ ball (0 : Euclidean4) 1 := (hFU' x).mp hx
      exact ⟨⟨F' x,ball_subset_closedBall hv⟩,mem_diskInterior.mpr (mem_ball_zero_iff.mp hv),hGF' x hx⟩
  let φ : OpenPartialHomeomorph ({p}ᶜ : Set M) Euclidean4 := {
    toFun := F'
    invFun := G'
    source := U
    target := UnitCap Euclidean4
    map_source' := fun x hx => (hFU' x).mp hx
    map_target' := fun y hy => (hGU' y).mp hy
    left_inv' := hGF'
    right_inv' := hFG'
    continuousOn_toFun := F'.continuous.continuousOn
    continuousOn_invFun := G'.continuous.continuousOn
    open_source := hU
    open_target := isOpen_ball }
  exact ⟨U,F',G',H',hU,capShift.isProperMap.comp hF,
    hG.comp capShift.symm.isProperMap,hH,hFU',hGU',hHU,hGF',hFG',b,hb,hbU,φ,rfl,rfl⟩

end Poincare4D.ProperCobordism
