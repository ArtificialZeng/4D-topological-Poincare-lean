import IdealPlacementTarget
import IdealPathTrace
import WhiteheadPlacedFlat

/-!
# Ideal design P5b-1: the placement of the capsules (proof)

`idealPlacement_holds : idealPlacementTarget`.

* `outerH st`: the outer map as a homeomorphism, the composite `conjH ≫ rotC idealShift ≫ affH` of the step chart.
* `stepMap_eq`: `idealStep_apply` restated; `placeMap_coreTube` follows by `pathMap_append`.
* Sub-solid-tori: `‖(outer st x).2 − childA‖ = childC · ‖x.2‖`; the bounds of `IdealStep` for the whole closed
  ball (`subTorus_subset_openT`, `disjoint_subTorus`).
* Path maps: continuity, the open tube and openness by induction on the path, from the step charts as open
  partial homeomorphisms whose source contains the frame.
* The lift: injective, continuous and open on the lift of `outer st ⁻¹' (open tube)` (the proof of the October
  `isOpen_image_parentLift` with `placeMap q st` in place of `spatialParent n`); flatness by
  `IsFlatTwoCell.image_of_openOn`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real Topology
open Poincare4D.BingShrinking (IsFlatTwoCell)
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT spanMap spanDomain heightLift truncDisk Ambient
  spanMap_image_subset norm_spanMap_snd_le truncDisk_subset_spanDomain splitAmbient continuous_splitAmbient)
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH conjH affH childA childC childC_ne)
open Poincare4D.ActualTypeIIHatchMeridian (childA_eq childC_eq)

/-- The open tube. -/
abbrev openT : Set (Real.Angle × ℂ) := univ ×ˢ ball (0 : ℂ) 2

theorem isOpen_openT : IsOpen openT := isOpen_univ.prod isOpen_ball

theorem openT_subset_stageT : openT ⊆ stageT := fun _ hx => ⟨hx.1, ball_subset_closedBall hx.2⟩

/-! ### The outer map -/

/-- The outer map as a homeomorphism. -/
def outerH (st : Step) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) :=
  (conjH (st.s ^^ true)).trans
    ((rotC idealShift).trans (affH (childA st.k) (childC (n := st.n)) (childC_ne (n := st.n))))

theorem outerH_apply (st : Step) (x : Real.Angle × ℂ) : outerH st x = outer st x := rfl

theorem stepMap_eq (st : Step) (p : Real.Angle × ℂ) :
    stepMap st p = outer st (tubeChart (twistH (gaugeH st.s p))) := by
  show idealStep (fun _ => st.s) st.k p = _
  rw [idealStep_apply]
  rfl

theorem norm_outer_sub (st : Step) (x : Real.Angle × ℂ) :
    ‖(outer st x).2 - childA st.k‖ = childC (n := st.n) * ‖x.2‖ := by
  have h : ‖(if (st.s ^^ true) = true then (starRingEnd ℂ) x.2 else x.2)‖ = ‖x.2‖ := norm_cIf (st.s ^^ true) x.2
  show ‖childA st.k + childC (n := st.n) • (if (st.s ^^ true) = true then (starRingEnd ℂ) x.2 else x.2) -
    childA st.k‖ = _
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (childC_pos (n := st.n)).le, h]

theorem outer_core_subset (st : Step) : outer st '' (univ ×ˢ closedBall (0 : ℂ) (17 / 64)) ⊆ subTorus st := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨mem_univ _, mem_closedBall.2 ?_⟩
  rw [dist_eq_norm, norm_outer_sub]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx.2) (childC_pos (n := st.n)).le

theorem outer_capsule_subset (st : Step) : outer st '' (spanMap '' spanDomain) ⊆ subTorus st := by
  refine (image_mono ?_).trans (outer_core_subset st)
  intro x hx
  have h := spanMap_image_subset hx
  exact ⟨h.1, closedBall_subset_closedBall (by norm_num) h.2⟩

theorem coreTube_subset_core (s : Bool) (r : List Step) :
    coreTube s r ⊆ univ ×ˢ closedBall (0 : ℂ) (17 / 64) := by
  rintro _ ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have hp : ‖(pathMap r x).2‖ ≤ 2 := mem_closedBall_zero_iff.1 (pathMap_mapsTo r hx).2
  exact ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_core_le (fun _ : Fin 1 => s) 0 hp)⟩

/-- The tubes below, seen in the capsule frame, are the design tubes. -/
theorem placeMap_coreTube (q : List Step) (st : Step) (r : List Step) :
    placeMap q st '' coreTube st.s r = pathMap (q ++ st :: r) '' stageT := by
  have h1 : outer st '' coreTube st.s r = stepMap st '' (pathMap r '' stageT) := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨pathMap r x, ⟨x, hx, rfl⟩, stepMap_eq st _⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩, (stepMap_eq st _).symm⟩
  show (pathMap q ∘ outer st) '' coreTube st.s r = _
  rw [image_comp, h1, pathMap_append, pathMap_cons, image_comp, image_comp]

/-! ### Sub-solid-tori -/

theorem subTorus_subset_openT (st : Step) : subTorus st ⊆ openT := by
  obtain ⟨n, k, s⟩ := st
  rintro ⟨a, z⟩ ⟨-, hz⟩
  refine ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
  have h1 : ‖z - childA k‖ ≤ childC (n := n) * (17 / 64) := by
    have := mem_closedBall.1 hz
    rwa [dist_eq_norm] at this
  have hk : (k.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.isLt
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hA : ‖childA k‖ = 2 * (k.val : ℝ) / ((n : ℝ) + 1) := by
    rw [childA_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖z‖ ≤ ‖childA k‖ + childC (n := n) * (17 / 64) := by
    calc ‖z‖ = ‖childA k + (z - childA k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖childA k‖ + ‖z - childA k‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  rw [hA, childC_eq] at h2
  have h3 : 2 * (k.val : ℝ) / ((n : ℝ) + 1) + 7 / (16 * ((n : ℝ) + 1)) * (17 / 64) < 2 := by
    rw [div_add' _ _ _ hn.ne', div_lt_iff₀ hn]
    have : 7 / (16 * ((n : ℝ) + 1)) * (17 / 64) * ((n : ℝ) + 1) = 119 / 1024 := by field_simp; ring
    nlinarith
  show ‖z‖ < 2
  linarith

theorem disjoint_subTorus {st st' : Step} (hn : st.n = st'.n) (hk : (st.k : ℕ) ≠ (st'.k : ℕ)) :
    Disjoint (subTorus st) (subTorus st') := by
  obtain ⟨n, k, s⟩ := st
  obtain ⟨n', k', s'⟩ := st'
  have hn' : n = n' := hn
  subst hn'
  have hk' : (k : ℕ) ≠ (k' : ℕ) := hk
  rw [Set.disjoint_left]
  rintro ⟨a, z⟩ ⟨-, hz⟩ ⟨-, hz'⟩
  have h1 : ‖z - childA k‖ ≤ childC (n := n) * (17 / 64) := by
    have := mem_closedBall.1 hz
    rwa [dist_eq_norm] at this
  have h2 : ‖z - childA k'‖ ≤ childC (n := n) * (17 / 64) := by
    have := mem_closedBall.1 hz'
    rwa [dist_eq_norm] at this
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd : ‖childA k - childA k'‖ ≤ 2 * (childC (n := n) * (17 / 64)) := by
    calc ‖childA k - childA k'‖ = ‖(z - childA k') - (z - childA k)‖ := by congr 1; ring
      _ ≤ ‖z - childA k'‖ + ‖z - childA k‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hkk : (1 : ℝ) ≤ |(k.val : ℝ) - (k'.val : ℝ)| := by
    have hne : (k.val : ℤ) ≠ (k'.val : ℤ) := fun e => hk' (by exact_mod_cast e)
    have : (1 : ℤ) ≤ |(k.val : ℤ) - (k'.val : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hne)
    exact_mod_cast this
  have hA : ‖childA k - childA k'‖ = 2 * |(k.val : ℝ) - (k'.val : ℝ)| / ((n : ℝ) + 1) := by
    rw [childA_eq, childA_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 2 * (k.val : ℝ) / ((n : ℝ) + 1) - 2 * (k'.val : ℝ) / ((n : ℝ) + 1) =
        2 * ((k.val : ℝ) - (k'.val : ℝ)) / ((n : ℝ) + 1) by ring, abs_div, abs_mul, abs_of_pos hnpos]
    norm_num
  rw [hA, childC_eq, div_le_iff₀ hnpos] at hd
  have e : 2 * (7 / (16 * ((n : ℝ) + 1)) * (17 / 64)) * ((n : ℝ) + 1) = 119 / 512 := by field_simp; ring
  rw [e] at hd
  linarith

/-! ### Path maps on the open tube -/

theorem stepMap_mapsTo_openT (st : Step) : MapsTo (stepMap st) openT openT := fun _ hp =>
  ⟨mem_univ _, mem_ball_zero_iff.2 (idealStep_norm_lt (fun _ => st.s) st.k (mem_ball_zero_iff.1 hp.2).le)⟩

theorem pathMap_mapsTo_openT : ∀ q : List Step, MapsTo (pathMap q) openT openT
  | [] => fun _ hx => hx
  | st :: l => by
    rw [pathMap_cons]
    exact (stepMap_mapsTo_openT st).comp (pathMap_mapsTo_openT l)

theorem pathMap_continuousOn : ∀ q : List Step, ContinuousOn (pathMap q) stageT
  | [] => continuousOn_id
  | st :: l => by
    rw [pathMap_cons]
    exact ((stepMap st).continuousOn.mono (stageT_subset_source (fun _ => st.s) st.k)).comp
      (pathMap_continuousOn l) (pathMap_mapsTo l)

theorem pathMap_isOpen_image : ∀ (q : List Step) {B : Set (Real.Angle × ℂ)}, IsOpen B → B ⊆ openT →
    IsOpen (pathMap q '' B)
  | [], B, hB, _ => by
    rw [pathMap_nil, image_id]
    exact hB
  | st :: l, B, hB, hBT => by
    rw [pathMap_cons, image_comp]
    have h1 : IsOpen (pathMap l '' B) := pathMap_isOpen_image l hB hBT
    have h2 : pathMap l '' B ⊆ (stepMap st).source := by
      rintro _ ⟨x, hx, rfl⟩
      exact stageT_subset_source (fun _ => st.s) st.k (openT_subset_stageT (pathMap_mapsTo_openT l (hBT hx)))
    exact (stepMap st).isOpen_image_of_subset_source h1 h2

/-! ### The lift -/

theorem heightLift_subset_core (θ : ℝ × ℝ → ℝ) : heightLift θ '' truncDisk 2 ⊆
    {x : Ambient | (x.1, x.2.2) ∈ (univ : Set Real.Angle) ×ˢ closedBall (0 : ℂ) (1 / 4)} := by
  rintro _ ⟨p, hp, rfl⟩
  have h1 : |p.2| ≤ 1 := (truncDisk_subset_spanDomain 2 hp).1
  refine ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩
  show ‖(spanMap p).2‖ ≤ 1 / 4
  exact norm_spanMap_snd_le h1

/-- The capsule region of a step: the lift of `outer st ⁻¹' (open tube)`. -/
def capDomain (st : Step) : Set Ambient := {x | outer st (x.1, x.2.2) ∈ openT}

theorem isOpen_capDomain (st : Step) : IsOpen (capDomain st) := by
  have hc : Continuous fun x : Ambient => outerH st (x.1, x.2.2) :=
    (outerH st).continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact isOpen_openT.preimage hc

theorem core_subset_capDomain (st : Step) :
    {x : Ambient | (x.1, x.2.2) ∈ (univ : Set Real.Angle) ×ˢ closedBall (0 : ℂ) (1 / 4)} ⊆ capDomain st := by
  intro x hx
  have h : ((x.1, x.2.2) : Real.Angle × ℂ) ∈ (univ : Set Real.Angle) ×ˢ closedBall (0 : ℂ) (17 / 64) :=
    ⟨hx.1, closedBall_subset_closedBall (by norm_num) hx.2⟩
  exact subTorus_subset_openT st (outer_core_subset st ⟨_, h, rfl⟩)

theorem injOn_lift4_placeMap (q : List Step) (st : Step) : InjOn (lift4 (placeMap q st)) (capDomain st) := by
  intro x hx y hy h
  have h1 : placeMap q st (x.1, x.2.2) = placeMap q st (y.1, y.2.2) := by
    have e1 : (lift4 (placeMap q st) x).1 = (lift4 (placeMap q st) y).1 := by rw [h]
    have e2 : (lift4 (placeMap q st) x).2.2 = (lift4 (placeMap q st) y).2.2 := by rw [h]
    exact Prod.ext e1 e2
  have h2 : x.2.1 = y.2.1 := by
    have e : (lift4 (placeMap q st) x).2.1 = (lift4 (placeMap q st) y).2.1 := by rw [h]
    exact e
  have h3 : outer st (x.1, x.2.2) = outer st (y.1, y.2.2) :=
    pathMap_injOn q (openT_subset_stageT hx) (openT_subset_stageT hy) h1
  have h4 : ((x.1, x.2.2) : Real.Angle × ℂ) = (y.1, y.2.2) := (outerH st).injective h3
  have e1 : x.1 = y.1 := by
    have := congrArg Prod.fst h4
    exact this
  have e2 : x.2.2 = y.2.2 := by
    have := congrArg Prod.snd h4
    exact this
  exact Prod.ext e1 (Prod.ext h2 e2)

theorem continuousOn_lift4_placeMap (q : List Step) (st : Step) :
    ContinuousOn (lift4 (placeMap q st)) (capDomain st) := by
  have hproj : Continuous fun x : Ambient => outerH st (x.1, x.2.2) :=
    (outerH st).continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hf : ContinuousOn (fun x : Ambient => pathMap q (outerH st (x.1, x.2.2))) (capDomain st) :=
    (pathMap_continuousOn q).comp hproj.continuousOn (fun x hx => openT_subset_stageT hx)
  exact (continuous_fst.comp_continuousOn hf).prodMk
    ((continuous_fst.comp continuous_snd).continuousOn.prodMk (continuous_snd.comp_continuousOn hf))

theorem isOpen_image_placeMap (q : List Step) (st : Step) {A : Set (Real.Angle × ℂ)} (hA : IsOpen A)
    (hAD : A ⊆ outer st ⁻¹' openT) : IsOpen (placeMap q st '' A) := by
  have e : placeMap q st '' A = pathMap q '' (outerH st '' A) := by
    rw [← image_comp]
    rfl
  rw [e]
  refine pathMap_isOpen_image q ((outerH st).isOpenMap A hA) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact hAD ha

/-- The lifted placement is an open map on open subsets of the capsule region. -/
theorem isOpen_image_lift4_placeMap (q : List Step) (st : Step) {V : Set Ambient} (hV : IsOpen V)
    (hVD : V ⊆ capDomain st) : IsOpen (lift4 (placeMap q st) '' V) := by
  have hD : IsOpen (outer st ⁻¹' openT) := isOpen_openT.preimage (outerH st).continuous
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  have hW : IsOpen ((fun p : (Real.Angle × ℂ) × ℝ => ((p.1.1, p.2, p.1.2) : Ambient)) ⁻¹' V) :=
    hV.preimage ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have hxW : splitAmbient x ∈ (fun p : (Real.Angle × ℂ) × ℝ => ((p.1.1, p.2, p.1.2) : Ambient)) ⁻¹' V := hx
  obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := isOpen_prod_iff.1 hW _ _ hxW
  refine ⟨((fun p : (Real.Angle × ℂ) × ℝ => ((p.1.1, p.2, p.1.2) : Ambient))) ''
    ((placeMap q st '' (A ∩ outer st ⁻¹' openT)) ×ˢ B), ?_, ?_, ?_⟩
  · rintro _ ⟨⟨_, b⟩, ⟨⟨a, ⟨haA, haT⟩, rfl⟩, hb⟩, rfl⟩
    have hmemV : ((a.1, b, a.2) : Ambient) ∈ V :=
      hAB (show ((a, b) : (Real.Angle × ℂ) × ℝ) ∈ A ×ˢ B from ⟨haA, hb⟩)
    exact ⟨((a.1, b, a.2) : Ambient), hmemV, rfl⟩
  · have hopenAB : IsOpen ((placeMap q st '' (A ∩ outer st ⁻¹' openT)) ×ˢ B) :=
      (isOpen_image_placeMap q st (hA.inter hD) inter_subset_right).prod hB
    have hhomeo : IsOpenMap (fun p : (Real.Angle × ℂ) × ℝ => ((p.1.1, p.2, p.1.2) : Ambient)) := by
      let h : (Real.Angle × ℂ) × ℝ ≃ₜ Ambient :=
        { toFun := fun p => (p.1.1, p.2, p.1.2)
          invFun := splitAmbient
          left_inv := fun p => rfl
          right_inv := fun x => rfl
          continuous_toFun := (continuous_fst.comp continuous_fst).prodMk
            (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
          continuous_invFun := continuous_splitAmbient }
      exact h.isOpenMap
    exact hhomeo _ hopenAB
  · exact ⟨⟨placeMap q st (x.1, x.2.2), x.2.1⟩, ⟨⟨(x.1, x.2.2), ⟨hxA, hVD hx⟩, rfl⟩, hxB⟩, rfl⟩

/-- **Every placed capsule disk with a flat lift is a flat 2-cell.** -/
theorem isFlatTwoCell_lift4 (q : List Step) (st : Step) {θ : ℝ × ℝ → ℝ}
    (hflat : IsFlatTwoCell (heightLift θ '' truncDisk 2)) :
    IsFlatTwoCell (lift4 (placeMap q st) '' (heightLift θ '' truncDisk 2)) :=
  Poincare4D.BingShrinking.Whitehead.IsFlatTwoCell.image_of_openOn hflat (isOpen_capDomain st)
    ((heightLift_subset_core θ).trans (core_subset_capDomain st))
    (continuousOn_lift4_placeMap q st) (injOn_lift4_placeMap q st)
    (fun _ hV hVD => isOpen_image_lift4_placeMap q st hV hVD)

/-- **The placement of the capsules** (frozen `idealPlacementTarget`). -/
theorem idealPlacement_holds : idealPlacementTarget :=
  ⟨stepMap_eq, placeMap_coreTube, outer_core_subset, outer_capsule_subset,
    fun st r => (image_mono (coreTube_subset_core st.s r)).trans (outer_core_subset st),
    subTorus_subset_openT, fun _ _ hn hk => disjoint_subTorus hn hk,
    fun q => ⟨pathMap_continuousOn q, pathMap_mapsTo_openT q, fun _ hB hBT => pathMap_isOpen_image q hB hBT⟩,
    heightLift_subset_core, injOn_lift4_placeMap, fun q st _ h => isFlatTwoCell_lift4 q st h⟩

end Poincare4D.IdealDesign
