import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadCollarVertical5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ObligationV2_5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transport absolute top shell paths through the pure upper 3-handle layer,
then through the actual regular-level homeomorphism. The radii are from the
prescribed control witness, not a subsequently chosen one. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer.BoundedSpreadAssembly
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

open private isPathConnected_eucSphere detour_path_around_locallyFinite_disjoint_closed_sets
  sphereToUnitDisk modelBelt3DiskCap continuous_modelBelt3DiskCap modelBelt3DiskCap_bijective
  modelBelt3DiskCap_mem_attach modelAttach3DiskCap continuous_modelAttach3DiskCap
  modelAttach3DiskCap_surjective modelAttach3DiskCap_corner isOpen_belt3_interior from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SlabConnectivityAndPasting5D
open private reverse_collinear_neg from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadAssembly5D

section UpperLayer
variable {X : Type} [MetricSpace X] [SecondCountableTopology X]
  [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
  {F r : X → ℝ} {hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
  {L a b : ℝ} {hreg_a : ∀ x : X, F x = a → ¬ IsCriticalPt 5 F x}
  [ChartedSpace Euc4 {x : X // F x = b}]
  (R : Morse3LayerPackage5D (r_sm := r) hF_sm L a b hreg_a)

private abbrev w2UpperFlowDomain : Set {x : X // F x = a} :=
  (⋃ j, (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q | q.1 ∉ ModelBelt3})ᶜ

private abbrev w2UpperBeltInterior (j : CritInStrip5D F a b) : Set {x : X // F x = b} :=
  R.hiBelt3 j '' {q | q.1 ∉ ModelAttach3}

private theorem w2_upperBelt_geometry (j : CritInStrip5D F a b) :
    IsClosed (Set.range (R.hiBelt3 j)) ∧ IsOpen (w2UpperBeltInterior R j) ∧
    IsPathConnected (Set.range (R.hiBelt3 j) \ w2UpperBeltInterior R j) := by
  let h : 0 < (1 : ℝ) := one_pos
  let f := R.hiBelt3 j ∘ modelBelt3DiskCap h
  have hf : Continuous f := (R.continuous_hiBelt3 j).comp (continuous_modelBelt3DiskCap h)
  have hfi : Injective f := (R.injective_hiBelt3 j).comp (modelBelt3DiskCap_bijective h).1
  have hf_range : Set.range f = Set.range (R.hiBelt3 j) :=
    (modelBelt3DiskCap_bijective h).2.range_comp _
  have hinner : w2UpperBeltInterior R j = f '' {p | ‖p.1.1‖ < 1} := by
    ext m
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, rfl⟩ := (modelBelt3DiskCap_bijective h).2 q
      exact ⟨p, lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) (fun he =>
        hq ((modelBelt3DiskCap_mem_attach h p).mpr he)), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, fun hq => (ne_of_lt hp) ((modelBelt3DiskCap_mem_attach h p).mp hq), rfl⟩
  let : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (unitSphere 2) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine ⟨hf_range ▸ (isCompact_range hf).isClosed, hinner.symm ▸ isOpen_belt3_interior f hf hfi, ?_⟩
  let g : unitSphere 3 × unitSphere 2 → {x : X // F x = b} := fun p => f (sphereToUnitDisk p.1, p.2)
  have hg : Continuous g := hf.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
  let : PathConnectedSpace (unitSphere 3) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_eucSphere (by decide : 1 < 3) zero_le_one)
  let : PathConnectedSpace (unitSphere 2) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_eucSphere (by decide : 1 < 2) zero_le_one)
  have heq : Set.range (R.hiBelt3 j) \ w2UpperBeltInterior R j = Set.range g := by
    rw [← hf_range, hinner, ← image_univ, ← Set.image_sdiff hfi]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hn : ‖p.1.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt hp.2)
      exact ⟨(⟨p.1.1, mem_sphere_zero_iff_norm.mpr hn⟩, p.2), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(sphereToUnitDisk p.1, p.2), ⟨mem_univ _, not_lt_of_ge (mem_sphere_zero_iff_norm.mp p.1.2).ge⟩, rfl⟩
  rw [heq]
  exact isPathConnected_range hg


private theorem w2_upperMiddle_path_to_flowDomain (hL : 0 ≤ L) (m : {x : X // F x = a}) :
    ∃ v : w2UpperFlowDomain R, ∃ p : Path m v.1,
      ∀ z ∈ Set.range p, |r z.1 - r m.1| ≤ 2 * (2 * L + 1 / 4 + 1 / 8) := by
  classical
  by_cases hm : m ∈ w2UpperFlowDomain R
  · refine ⟨⟨m, hm⟩, Path.refl m, ?_⟩
    rintro _ ⟨t, rfl⟩
    change |r m.1 - r m.1| ≤ _
    rw [sub_self, abs_zero]
    linarith
  · obtain ⟨j, q, _, hq⟩ := mem_iUnion.mp (not_not.mp hm)
    let ha : 0 < (1 : ℝ) := one_pos
    obtain ⟨p, rfl⟩ := modelAttach3DiskCap_surjective ha q
    obtain ⟨w, hw⟩ := (isPathConnected_eucSphere (by decide : 1 < 2) zero_le_one).nonempty
    let w' : unitSphere 2 := ⟨w, hw⟩
    let f : unitDisk 2 → {x : X // F x = a} := fun d => (R.hi.attach3 j (modelAttach3DiskCap ha (p.1, d))).1
    have hf : Continuous f := continuous_subtype_val.comp
      ((R.hi.attach3 j).continuous.comp ((continuous_modelAttach3DiskCap ha).comp
        (continuous_const.prodMk continuous_id)))
    let v := f (sphereToUnitDisk w')
    have hv : v ∈ w2UpperFlowDomain R := by
      intro hv
      obtain ⟨i, qi, hqi, hei⟩ := mem_iUnion.mp hv
      let qj := modelAttach3DiskCap ha (p.1, sphereToUnitDisk w')
      have hmemj : v ∈ R.hi.C j := (R.hi.attach3 j qj).2
      have hmemi : v ∈ R.hi.C i := hei ▸ (R.hi.attach3 i qi).2
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (R.hi.disjoint_C hne) hmemi hmemj
      subst i
      have hqeq : qi = qj := (R.hi.attach3 j).injective (Subtype.ext hei)
      exact hqi (hqeq ▸ modelAttach3DiskCap_corner ha (p.1, w'))
    let : PathConnectedSpace (unitDisk 2) := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : Euc 2) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    let path : Path p.2 (sphereToUnitDisk w') := PathConnectedSpace.somePath _ _
    refine ⟨⟨v, hv⟩, (path.map hf).cast hq.symm rfl, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hcontrol (d : unitDisk 2) :
        |r (f d).1 - r j.1| ≤ 2 * L + 1 / 4 + 1 / 8 := by
      let a := modelAttach3DiskCap ha (p.1, d)
      have heq : (R.hi.botEmb (R.hi.attach3 j a).1).1 = (f d).1 :=
        R.botEmb_val _
      rw [R.hi.botEmb_attach3] at heq
      rw [← heq]
      exact R.h3_spread j ⟨a.1, a.2.1⟩
    change |r (f (path t)).1 - r m.1| ≤ _
    have hm_r := hcontrol p.2
    change |r ((R.hi.attach3 j (modelAttach3DiskCap ha p)).1).1 - r j.1| ≤ _ at hm_r
    change (R.hi.attach3 j (modelAttach3DiskCap ha p)).1 = m at hq
    rw [hq] at hm_r
    have ht := hcontrol (path t)
    rw [abs_le] at hm_r ht ⊢
    constructor <;> linarith


include R in
/-- Absolute shell paths on the true top level give absolute shell paths on
the bottom level of the pure 3-handle layer. The detours around each belt are
bounded by that handle's spread, independent of how many belts are met. -/
theorem w2_middleShellPaths_of_upper3Layer (hL : 0 ≤ L) (C : ℝ)
    (hC : 0 ≤ C) (hpaths : HasControlledPaths (fun m : {x : X // F x = b} => r m.1) C) :
    HasControlledPaths (fun m : {x : X // F x = a} => r m.1)
      (4 * (2 * L + 1 / 4 + 1 / 8) + C + 2 * (2 * L + 1 / 4) + 2) := by
  let rMid : {x : X // F x = a} → ℝ := fun m => r m.1
  let top : {x : X // F x = b} → ℝ := fun m => r (R.hi.collarHiHomeo.symm (m, 0)).1.1
  let K : ℝ := 2 * L + 1 / 4 + 1 / 8
  let C₁ : ℝ := C + 2 * (2 * L + 1 / 4)
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; linarith
  have htop : HasControlledPaths top C₁ :=
    hpaths.of_radius_error (fun z => R.collarHi_spread z 0)
  have hflow (v : w2UpperFlowDomain R) : top (R.hiFlow v).1 = rMid v.1 := by
    change r (R.hi.collarHiHomeo.symm ((R.hiFlow v).1, 0)).1.1 = r v.1.1
    rw [R.hiFlow_collar v, R.botEmb_val v.1]
  intro x y
  obtain ⟨v, p, hp⟩ := w2_upperMiddle_path_to_flowDomain R hL x
  obtain ⟨w, q, hq⟩ := w2_upperMiddle_path_to_flowDomain R hL y
  obtain ⟨η, hη⟩  := htop (R.hiFlow v).1 (R.hiFlow w).1
  have hnear₁ : |top (R.hiFlow v).1 - rMid x| ≤ 2 * K := by
    rw [hflow]
    exact hp _ ⟨1, p.target⟩
  have hnear₂ : |top (R.hiFlow w).1 - rMid y| ≤ 2 * K := by
    rw [hflow]
    exact hq _ ⟨1, q.target⟩
  let lo := min (rMid x) (rMid y)
  let hi := max (rMid x) (rMid y)
  have hηbounds (z : {x : X // F x = b}) (hz : z ∈ Set.range η) :
      lo - (2 * K + C₁) ≤ top z ∧ top z ≤ hi + (2 * K + C₁) := by
    have h := hη hz
    change _ - C₁ ≤ top z ∧ top z ≤ _ + C₁ at h
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hnear₁
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hnear₂
    have hl : lo - 2 * K ≤ min (top (R.hiFlow v).1) (top (R.hiFlow w).1) :=
      le_min (by dsimp [lo]; linarith [min_le_left (rMid x) (rMid y)])
        (by dsimp [lo]; linarith [min_le_right (rMid x) (rMid y)])
    have hu : max (top (R.hiFlow v).1) (top (R.hiFlow w).1) ≤ hi + 2 * K :=
      max_le (by dsimp [hi]; linarith [le_max_left (rMid x) (rMid y)])
        (by dsimp [hi]; linarith [le_max_right (rMid x) (rMid y)])
    constructor <;> linarith [h.1, h.2]
  let belt := fun j => Set.range (R.hiBelt3 j)
  let inner := w2UpperBeltInterior R
  have hinner (j : CritInStrip5D F a b) : inner j ⊆ belt j := image_subset_range _ _
  obtain ⟨η', hη', hηavoid⟩ := detour_path_around_locallyFinite_disjoint_closed_sets η belt inner
    R.disjoint_hiBelt3 (fun j => (w2_upperBelt_geometry R j).1)
    (fun j => (w2_upperBelt_geometry R j).2.1) hinner
    (fun j => (w2_upperBelt_geometry R j).2.2) R.locallyFinite_hiBelt3
    (fun j hj => (R.hiFlow v).2 (mem_iUnion.mpr ⟨j, hj⟩))
    (fun j hj => (R.hiFlow w).2 (mem_iUnion.mpr ⟨j, hj⟩))
  have hbelt (j : CritInStrip5D F a b) {z : {x : X // F x = b}} (hz : z ∈ belt j) :
      |top z - r j.1| ≤ K := by
    obtain ⟨a, rfl⟩ := hz
    unfold top
    rw [R.hiBelt3_collar]
    exact R.h3_spread j ⟨a.1, a.2.1⟩
  let S : Set {x : X // F x = b} := (⋃ j, inner j)ᶜ
  have hη'S (t : unitInterval) : η' t ∈ S := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hηavoid j) (mem_range_self t) hj
  let ηS : Path (R.hiFlow v) (R.hiFlow w) :=
    { toFun := fun t => (⟨η' t, hη'S t⟩ : S)
      continuous_toFun := η'.continuous.subtype_mk _
      source' := Subtype.ext η'.source
      target' := Subtype.ext η'.target }
  let mid : Path v.1 w.1 :=
    (ηS.map (continuous_subtype_val.comp R.hiFlow.symm.continuous)).cast
      (congrArg Subtype.val (R.hiFlow.symm_apply_apply v)).symm
      (congrArg Subtype.val (R.hiFlow.symm_apply_apply w)).symm
  refine ⟨(p.trans mid).trans q.symm, ?_⟩
  rw [Path.trans_range, Path.trans_range, Path.symm_range]
  intro z hz
  change lo - (4 * (2 * L + 1 / 4 + 1 / 8) + C + 2 * (2 * L + 1 / 4) + 2) ≤ rMid z ∧
    rMid z ≤ hi + (4 * (2 * L + 1 / 4 + 1 / 8) + C + 2 * (2 * L + 1 / 4) + 2)
  have hcost : 4 * (2 * L + 1 / 4 + 1 / 8) + C + 2 * (2 * L + 1 / 4) + 2 = 4 * K + C₁ + 2 := by dsimp [K, C₁]; ring
  rw [hcost]
  rcases hz with (hz | ⟨t, rfl⟩) | hz
  · have hp' : |rMid z - rMid x| ≤ 2 * K := hp _ hz
    obtain ⟨h₁, h₂⟩ := abs_le.mp hp'
    dsimp [lo, hi]
    constructor <;> linarith [min_le_left (rMid x) (rMid y), le_max_left (rMid x) (rMid y)]
  · change lo - _ ≤ rMid (R.hiFlow.symm (ηS t)).1 ∧ rMid (R.hiFlow.symm (ηS t)).1 ≤ hi + _
    rw [← hflow (R.hiFlow.symm (ηS t)), R.hiFlow.apply_symm_apply]
    change lo - _ ≤ top (η' t) ∧ top (η' t) ≤ hi + _
    rcases hη' (mem_range_self t) with hz | hz
    · have h := hηbounds _ hz
      constructor <;> linarith [h.1, h.2]
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      obtain ⟨u, hu, hu'⟩ := j.2
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hbelt j.1 hj)
      obtain ⟨h₃, h₄⟩ := abs_le.mp (hbelt j.1 hu)
      have h := hηbounds u hu'
      constructor <;> linarith [h.1, h.2]
  · have hq' : |rMid z - rMid y| ≤ 2 * K := hq _ hz
    obtain ⟨h₁, h₂⟩ := abs_le.mp hq'
    dsimp [lo, hi]
    constructor <;> linarith [min_le_right (rMid x) (rMid y), le_max_right (rMid x) (rMid y)]


end UpperLayer

/-- Shell paths are transported by a homeomorphism, with radius precomposition. -/
theorem w2_controlledPaths_homeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {r : B → ℝ} {C : ℝ} (e : A ≃ₜ B) (h : HasControlledPaths r C) :
    HasControlledPaths (fun x : A => r (e x)) C := by
  intro x y
  obtain ⟨p, hp⟩ := h (e x) (e y)
  refine ⟨(p.map e.symm.continuous).cast (e.symm_apply_apply x).symm
    (e.symm_apply_apply y).symm, ?_⟩
  rintro _ ⟨t, rfl⟩
  change min (r (e x)) (r (e y)) - C ≤ r (e (e.symm (p t))) ∧
    r (e (e.symm (p t))) ≤ max (r (e x)) (r (e y)) + C
  rw [e.apply_symm_apply]
  exact hp ⟨t, rfl⟩

section Capped
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

set_option maxHeartbeats 1200000 in
/-- The pure 2/3 structure with vertical collars and true top shell paths
supplies shell paths on its actual middle level for its prescribed control map.
No top marking of an arbitrary auxiliary regular cobordism is required. -/
theorem w2_middleShellPaths_of_verticalCollar_5d
    (S : BoundedSpreadPure23Data5D hU D eU δ) (C_col_v : BoundedSpreadVerticalCollar5D S)
    (hTop : HasControlledPaths (fun u : U => (S.Wctrl.r (cappedTop U u)).1) (1 / 2)) :
    Step2MiddleShellPaths5D S := by
  letI : ChartedSpace Euc5 (CappedExt U) := CappedExt.chartedSpace hU
  letI : IsManifold (𝓘(ℝ, Euc5)) ∞ (CappedExt U) := CappedExt.isManifold hU
  let C_col := C_col_v.toBoundedSpreadPure23Collar5D
  let L := S.R_spread
  have hL : 0 ≤ L := S.R_spread_pos.le
  obtain ⟨X_ext, hX_nn, hX_pos, hspread⟩ := extendedField_spread S C_col_v
  obtain ⟨hcrit_to_int, hcrit_int⟩ := FExt_critical_points S C_col
  let crit : Set (CappedExt U) := {z | IsCriticalPt 5 (FExt S C_col) z}
  have hfin' (B : ℝ) : {z ∈ crit | rExt S z ≤ B}.Finite := by
    apply ((S.crit_in_sublevel_finite B).image (CappedExt.iotaInt U)).subset
    intro z hz
    obtain ⟨w, rfl, hw⟩ := hcrit_to_int z hz.1
    exact ⟨w, ⟨hw, by simpa only [rExt_iotaInt] using hz.2⟩, rfl⟩
  obtain ⟨slabCut, δ_wall, hslab_mono, hslab_unbdd, hδ_pos, hgap, hfree'⟩ :=
    exists_buffered_radius_cuts (rExt S) crit hfin' (L := 2 * L + 1 / 4) (by linarith)
  have hfree (w : CappedInterior U) (hw : IsCriticalPt 5 (S.F_self ∘ Subtype.val) w)
      (k : ℕ) : δ_wall k < |S.r_sm w.1 - slabCut k| := by
    simpa only [rExt_iotaInt] using hfree' (CappedExt.iotaInt U w) ((hcrit_int w).mpr hw) k
  have hrF_sm := contMDiff_rExt_and_FExt S C_col
  have hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) := hrF_sm.1
  have hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C_col) := hrF_sm.2
  have hPure23 := S.hPure23
  have hSameLevel := S.hSameLevel
  have hneg : ∀ s t, s ≤ t → ∀ γ : ℝ → CappedExt U, IsPosCollinearCurveBS X_ext.neg γ s t →
      |rExt S (γ t) - rExt S (γ s)| ≤ L := by
    intro s t hst γ hγ
    have h := hspread s t hst (fun u => γ (s + t - u)) (reverse_collinear_neg hγ)
    change |rExt S (γ (s + t - t)) - rExt S (γ (s + t - s))| ≤ L at h
    rw [show s + t - t = s by ring, show s + t - s = t by ring, abs_sub_comm] at h
    exact h
  have hfin (B : ℝ) :
      {z : CappedExt U | rExt S z ≤ B ∧ IsCriticalPt 5 (FExt S C_col) z}.Finite := by
    apply ((S.crit_in_sublevel_finite B).image (CappedExt.iotaInt U)).subset
    intro z hz
    obtain ⟨w, rfl, hw⟩ := hcrit_to_int z hz.2
    exact ⟨w, ⟨hw, by simpa only [rExt_iotaInt] using hz.1⟩, rfl⟩
  -- Helper: transport any `C^∞` Morse chart of `S.F_self` on `CappedInterior U` to `CappedExt U`!
  have hmorse_chart_ext : ∀ (z : CappedExt U) (idx : ℕ),
      IsCriticalPt 5 (FExt S C_col) z →
      (∀ w : CappedInterior U, z = CappedExt.iotaInt U w → (S.critIdx w).1 = idx) →
      ∃ φ : OpenPartialHomeomorph (CappedExt U) Euc5,
        z ∈ φ.source ∧ φ z = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, FExt S C_col (φ.symm y) = FExt S C_col z + morseQuad idx 5 y := by
    intro z idx hcz hidx
    obtain ⟨w, rfl, hcw⟩ := hcrit_to_int z hcz
    obtain ⟨k, hk_le, φ, hw_src, hφw, hφ_sm, hφs_sm, hφ_quad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse w hcw
    have hk_eq : k = idx := by
      have h1 := S.critIdx_unique w hcw k hk_le φ hw_src hφw (hφ_sm.of_le (by simp)) (hφs_sm.of_le (by simp)) hφ_quad
      rw [h1, hidx w rfl]
    subst hk_eq
    have hopen_src : IsOpen (CappedExt.iotaInt U '' φ.source) := by
      have hpre : CappedExt.iotaInt U '' φ.source =
          Subtype.val '' ((fun z : extInt U => CappedExt.iotaIntInv U z.1 z.2) ⁻¹' φ.source) := by
        ext z'; constructor
        · rintro ⟨w', hw', rfl⟩
          exact ⟨⟨CappedExt.iotaInt U w', w'.2⟩,
            by change CappedExt.iotaIntInv U (CappedExt.iotaInt U w') w'.2 ∈ φ.source; rwa [CappedExt.iotaIntInv_iotaInt],
            rfl⟩
        · rintro ⟨⟨z', hz'⟩, hmem, rfl⟩
          exact ⟨CappedExt.iotaIntInv U z' hz', hmem, CappedExt.iotaInt_iotaIntInv U z' hz'⟩
      rw [hpre]
      have hcont_inv : Continuous (fun z : extInt U => CappedExt.iotaIntInv U z.1 z.2) :=
        (((CappedExt.continuous_fst U).comp continuous_subtype_val).prodMk
          (((CappedExt.continuous_snd U).comp continuous_subtype_val).subtype_mk _)).subtype_mk _ |>.subtype_mk _
      exact (isOpen_extInt U).isOpenMap_subtype_val _ (φ.open_source.preimage hcont_inv)
    let φ' : OpenPartialHomeomorph (CappedExt U) Euc5 :=
      { toFun := fun z' => if h : 0 < z'.val.2 ∧ z'.val.2 < 1 then φ (CappedExt.iotaIntInv U z' h) else 0
        invFun := fun y => CappedExt.iotaInt U (φ.symm y)
        source := CappedExt.iotaInt U '' φ.source
        target := φ.target
        map_source' := by
          rintro _ ⟨w', hw', rfl⟩
          have hw'_ext : 0 < (CappedExt.iotaInt U w').val.2 ∧ (CappedExt.iotaInt U w').val.2 < 1 := w'.2
          rw [dite_eq_left hw'_ext, CappedExt.iotaIntInv_iotaInt]
          exact φ.map_source hw'
        map_target' := fun y hy => ⟨φ.symm y, φ.map_target hy, rfl⟩
        left_inv' := by
          rintro _ ⟨w', hw', rfl⟩
          have hw'_ext : 0 < (CappedExt.iotaInt U w').val.2 ∧ (CappedExt.iotaInt U w').val.2 < 1 := w'.2
          rw [dite_eq_left hw'_ext, CappedExt.iotaIntInv_iotaInt, φ.left_inv hw']
        right_inv' := fun y hy => by
          have hφy_ext : 0 < (CappedExt.iotaInt U (φ.symm y)).val.2 ∧ (CappedExt.iotaInt U (φ.symm y)).val.2 < 1 := (φ.symm y).2
          rw [dite_eq_left hφy_ext, CappedExt.iotaIntInv_iotaInt, φ.right_inv hy]
        open_source := hopen_src
        open_target := φ.open_target
        continuousOn_toFun := by
          intro z' hz'
          rcases hz' with ⟨w', hw', rfl⟩
          let f : CappedExt U → CappedInterior U := fun z₀ =>
            if h : 0 < z₀.val.2 ∧ z₀.val.2 < 1 then CappedExt.iotaIntInv U z₀ h else w'
          have hfw : f (CappedExt.iotaInt U w') = w' := by
            have hw'_ext : 0 < (CappedExt.iotaInt U w').val.2 ∧ (CappedExt.iotaInt U w').val.2 < 1 := w'.2
            dsimp only [f]; rw [dite_eq_left hw'_ext, CappedExt.iotaIntInv_iotaInt]
          have hf_cont : ContinuousAt f (CappedExt.iotaInt U w') :=
            (CappedExt.contMDiffAt_iotaIntInv hU f (CappedExt.iotaInt U w') w'.2 fun z₀ hz₀ => by
              have hz₀' : 0 < z₀.val.2 ∧ z₀.val.2 < 1 := hz₀
              dsimp only [f]; rw [dite_eq_left hz₀']).continuousAt
          have hφ_cont : ContinuousAt φ (f (CappedExt.iotaInt U w')) := by
            rw [hfw]; exact (φ.continuousOn w' hw').continuousAt (φ.open_source.mem_nhds hw')
          refine ((hφ_cont.comp hf_cont).congr ?_).continuousWithinAt
          filter_upwards [(isOpen_extInt U).mem_nhds w'.2] with z₀ hz₀
          have hz₀' : 0 < z₀.val.2 ∧ z₀.val.2 < 1 := hz₀
          change φ (f z₀) = if h : 0 < z₀.val.2 ∧ z₀.val.2 < 1 then φ (CappedExt.iotaIntInv U z₀ h) else 0
          dsimp only [f]; rw [dite_eq_left hz₀', dite_eq_left hz₀']
        continuousOn_invFun := (CappedExt.continuous_iotaInt U).comp_continuousOn φ.continuousOn_symm }
    refine ⟨φ', ⟨w, hw_src, rfl⟩, ?_, ?_, ?_, ?_⟩
    · have hw_ext : 0 < (CappedExt.iotaInt U w).val.2 ∧ (CappedExt.iotaInt U w).val.2 < 1 := w.2
      change (if h : 0 < (CappedExt.iotaInt U w).val.2 ∧ (CappedExt.iotaInt U w).val.2 < 1 then _ else _) = 0
      rw [dite_eq_left hw_ext, CappedExt.iotaIntInv_iotaInt, hφw]
    · intro z' hz'
      rcases hz' with ⟨w', hw', rfl⟩
      let f : CappedExt U → CappedInterior U := fun z₀ =>
        if h : 0 < z₀.val.2 ∧ z₀.val.2 < 1 then CappedExt.iotaIntInv U z₀ h else w'
      have hf_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ f (CappedExt.iotaInt U w') :=
        CappedExt.contMDiffAt_iotaIntInv hU f (CappedExt.iotaInt U w') w'.2 fun z₀ hz₀ => by
          have hz₀' : 0 < z₀.val.2 ∧ z₀.val.2 < 1 := hz₀
          dsimp only [f]; rw [dite_eq_left hz₀']
      have hφ_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ (f (CappedExt.iotaInt U w')) := by
        have hfw : f (CappedExt.iotaInt U w') = w' := by
          have hw'_ext : 0 < (CappedExt.iotaInt U w').val.2 ∧ (CappedExt.iotaInt U w').val.2 < 1 := w'.2
          dsimp only [f]; rw [dite_eq_left hw'_ext, CappedExt.iotaIntInv_iotaInt]
        rw [hfw]; exact hφ_sm.contMDiffAt (φ.open_source.mem_nhds hw')
      exact ((hφ_at.comp (CappedExt.iotaInt U w') hf_at).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extInt U).mem_nhds w'.2] with z₀ hz₀
        have hz₀' : 0 < z₀.val.2 ∧ z₀.val.2 < 1 := hz₀
        change (if h : 0 < z₀.val.2 ∧ z₀.val.2 < 1 then φ (CappedExt.iotaIntInv U z₀ h) else 0) = φ (f z₀)
        dsimp only [f]; rw [dite_eq_left hz₀', dite_eq_left hz₀'])).contMDiffWithinAt
    · exact (CappedExt.contMDiff_iotaInt hU).comp_contMDiffOn hφs_sm
    · intro y hy
      change FExt S C_col (CappedExt.iotaInt U (φ.symm y)) = _
      rw [FExt_iotaInt, FExt_iotaInt]
      exact hφ_quad y hy
  obtain ⟨P_hi⟩ := exists_boundedSpread_upper3HandleLayer_5d hF_sm hr_sm hslab_mono hslab_unbdd
    hδ_pos hL hgap hneg (a := 5 / 2) (v := 3) (b := 11 / 2) (by norm_num) (by norm_num)
    (fun B => isCompact_ext_sublevel S C_col (by norm_num) le_rfl B) hX_nn
    (fun z => (hX_pos z).mpr)
    (fun z hza _ hcz => by
      obtain ⟨w, rfl, hcw⟩ := hcrit_to_int z hcz
      rw [FExt_iotaInt] at hza ⊢
      have hval := hSameLevel w hcw
      rcases hPure23 w hcw with h2 | h3
      · rw [h2] at hval; norm_num at hval; linarith
      · rw [h3] at hval; norm_num at hval; exact hval)
    (fun z _ _ hcz k => by
      obtain ⟨w, rfl, hw⟩ := hcrit_to_int z hcz
      simpa only [rExt_iotaInt] using hfree w hw k)
    (fun B => (hfin B).subset fun _ hz => ⟨hz.1, hz.2.2.2⟩)
    (fun z hza _ hcz => hmorse_chart_ext z 3 hcz fun w hw => by
      subst hw; rw [FExt_iotaInt] at hza
      have hcw := (hcrit_int w).mp hcz
      have hval := hSameLevel w hcw
      rcases hPure23 w hcw with h2 | h3
      · rw [h2] at hval; norm_num at hval; linarith
      · exact h3)

  let eTop := extTopLevelEquiv S C_col
  have htop0 :
      HasControlledPaths (fun x : {z : CappedExt U // FExt S C_col z = 11 / 2} =>
        (S.Wctrl.r (cappedTop U (eTop x))).1) (1 / 2) :=
    w2_controlledPaths_homeo eTop hTop
  have htop1 :
      HasControlledPaths (fun x : {z : CappedExt U // FExt S C_col z = 11 / 2} => rExt S x.1)
        (1 / 2 + 2 * (1 / 8)) := by
    apply htop0.of_radius_error
    intro x
    have hxt (u : U) : rExt S (eTop.symm u).1 = S.r_sm (cappedTop U u) := by
      have hu : (eTop.symm u).1.val.2 = 1 := rfl
      unfold rExt
      rw [dite_eq_right (by rw [hu]; norm_num), dite_eq_right (by rw [hu]; norm_num)]
      rfl
    have hxt' := hxt (eTop x)
    rw [eTop.symm_apply_apply] at hxt'
    rw [hxt']
    exact (S.r_sm_close (cappedTop U (eTop x))).le
  have hreg_b : ∀ z : CappedExt U, FExt S C_col z = 11 / 2 → ¬ IsCriticalPt 5 (FExt S C_col) z :=
    fun z hz hcz => by
      obtain ⟨w, rfl, hw⟩ := hcrit_to_int z hcz
      rw [FExt_iotaInt] at hz
      linarith [(S.F_self_int_bounds w).2]
  letI : ChartedSpace Euc4 {z : CappedExt U // FExt S C_col z = 11 / 2} :=
    regularLevelChartedSpace hF_sm hreg_b
  let C_mid : ℝ := 4 * (2 * L + 1 / 4 + 1 / 8) + (1 / 2 + 2 * (1 / 8)) + 2 * (2 * L + 1 / 4) + 2
  have hmid0 : HasControlledPaths
      (fun x : {z : CappedExt U // FExt S C_col z = 5 / 2} => rExt S x.1) C_mid :=
    w2_middleShellPaths_of_upper3Layer P_hi hL _ (by norm_num) htop1
  let eMid := extInteriorLevelEquiv S C_col
    (by norm_num : (-1 / 2 : ℝ) < 5 / 2) (by norm_num : (5 / 2 : ℝ) < 11 / 2)
  have hmid1 : HasControlledPaths (fun x : BKKPR20MiddleLevel5D S => rExt S (eMid.symm x).1) C_mid :=
    w2_controlledPaths_homeo eMid.symm hmid0
  refine ⟨C_mid + 2 * (1 / 8), by dsimp [C_mid]; linarith, ?_⟩
  apply hmid1.of_radius_error
  intro x
  change |(S.Wctrl.r x.1.1).1 - rExt S (CappedExt.iotaInt U x.1)| ≤ 1 / 8
  rw [rExt_iotaInt, abs_sub_comm]
  exact (S.r_sm_close x.1.1).le

end Capped
#print axioms w2_middleShellPaths_of_upper3Layer
#print axioms w2_middleShellPaths_of_verticalCollar_5d
end Poincare4DModern.Outer.BoundedSpreadAssembly
