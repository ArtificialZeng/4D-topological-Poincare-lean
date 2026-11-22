import I3WSignedRadial
import I5XCollarShellStability
import I5XCollarPolar
import DGPAtlasSmoothing
import DGPAtlasEmbedding
import I3CGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U I3V I5X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Continuous signed interior disk request from a closed-side null-homotopy -/

theorem signed_collar_seed {B X O_rad : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) (mode : Mode) (G : I5PeriodicEmbeddedRead N B)
    (hOradOpen : IsOpen O_rad) (hOradSub : O_rad ⊆ B ∩ interiorStratum U)
    (hGOrad : G.germ.read '' sphere 0 1 ⊆ O_rad)
    {p₀ : W U} (H_null : C(unitInterval × CollarSphere, W U))
    (hH0 : ∀ q, H_null (0, q) = G.germ.read q.val)
    (hH1 : ∀ q, H_null (1, q) = p₀)
    (hHCl : ∀ p, (if mode = .subtract then H_null p ∈ X else H_null p ∈ (interior X)ᶜ) ∧ H_null p ∈ B) :
    ∃ Q : InteriorDiskRequest B X N mode,
      (∀ q : CollarSphere, Q.seed q.val = G.germ.read q.val) ∧
      (∀ z : Disk 2, Q.r < ‖z‖ → ‖z‖ ≤ 1 → Q.seed z ∈ O_rad) := by
  obtain ⟨d, a, hd, ha, haO, haC, haL, haR⟩ := signed_radial_candidate N mode G hOradOpen hGOrad
  let Ω : Set (Disk 2) := ({0} : Set (Disk 2))ᶜ
  have hSΩ : sphere (0 : Disk 2) 1 ⊆ Ω := fun z hz h0 => by
    have := mem_sphere_zero_iff_norm.mp hz; simp [mem_singleton_iff.mp h0] at this
  have hSI : a '' sphere (0 : Disk 2) 1 ⊆ interiorStratum U := by
    rintro _ ⟨z, hz, rfl⟩; exact (hOradSub (haO (hSΩ hz))).2
  obtain ⟨r₀, hr₀, hr₀lt, _, hr₀Inj, hr₀Rank⟩ :=
    collar_shell_rank_inj isOpen_compl_singleton ha hSΩ hSI (G.germ.injOn.congr haC.symm) haR
  let r_in : ℝ := (r₀ + 1) / 2
  have hrin_gt : r₀ < r_in := by dsimp [r_in]; linarith
  have hrin_lt : r_in < 1 := by dsimp [r_in]; linarith
  have hrin_pos : 0 < r_in := hr₀.trans hrin_gt
  have haSide (z : Disk 2) (hz0 : z ≠ 0) (hzlt : ‖z‖ < 1) : a z ∈ coreSide X mode := by
    have hL := haL z hz0
    have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
    have hsq : ‖z‖ ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (norm_nonneg z)]; exact hzlt
    have hneg : (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) < 0 := div_neg_of_neg_of_pos (by linarith) hpos
    cases hm : mode
    · simp only [hm, ↓reduceIte] at hL
      have hlt : N.ρ (a z) < N.c := by
        rw [hL]; unfold collarClock; have := mul_neg_of_pos_of_neg hd hneg; linarith
      intro hX; exact not_lt_of_ge ((Set.ext_iff.mp N.eq _).mp hX) hlt
    · simp only [hm, reduceCtorEq, ↓reduceIte] at hL
      have hgt : N.c < N.ρ (a z) := by
        rw [hL]; unfold collarClock; have := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hd) hneg; linarith
      exact (neat_interior_eq N).symm.subset hgt
  let fa : C(CollarSphere, W U) :=
    ⟨fun q => a (r_in • q.val),
     ha.continuousOn.comp_continuous (by fun_prop) (fun q =>
       smul_ne_zero hrin_pos.ne' (hSΩ q.property))⟩
  let gG : C(CollarSphere, W U) := ⟨fun q => G.germ.read q.val,
    (G.germ.smooth.continuousOn.comp_continuous continuous_subtype_val (fun q => hSΩ q.property))⟩
  let H_rad : fa.Homotopy gG :=
    { toFun := fun p => a (((1 - (p.1 : ℝ)) * r_in + (p.1 : ℝ)) • p.2.val)
      continuous_toFun := ha.continuousOn.comp_continuous (by fun_prop)
        (fun p => by
          have hrp : 0 < (1 - (p.1 : ℝ)) * r_in + (p.1 : ℝ) := by
            have h1 : (1 - (p.1 : ℝ)) * r_in ≥ 0 := mul_nonneg (sub_nonneg.mpr p.1.property.2) hrin_pos.le
            by_cases h0 : (p.1 : ℝ) = 0
            · rw [h0]; linarith
            · have hp : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.property.1 (Ne.symm h0); linarith
          exact smul_ne_zero hrp.ne' (hSΩ p.2.property))
      map_zero_left := fun q => congrArg a (by
        change ((1 - (0 : ℝ)) * r_in + 0) • q.val = r_in • q.val; rw [sub_zero, one_mul, add_zero])
      map_one_left := fun q => by
        change a (((1 - (1 : ℝ)) * r_in + 1) • q.val) = G.germ.read q.val
        rw [sub_self, zero_mul, zero_add, one_smul]; exact haC q.property }
  let H_c : gG.Homotopy (ContinuousMap.const CollarSphere p₀) :=
    { toFun := H_null, continuous_toFun := H_null.continuous, map_zero_left := hH0, map_one_left := hH1 }
  let H_all := H_rad.trans H_c
  let isSub : Bool := decide (mode = .subtract)
  have hHAllSide (p : unitInterval × CollarSphere) :
      (if isSub then H_all p ∈ X else H_all p ∈ (interior X)ᶜ) ∧ H_all p ∈ B := by
    rw [ContinuousMap.Homotopy.trans_apply]
    by_cases ht : (p.1 : ℝ) ≤ 1 / 2
    · rw [dif_pos ht]
      let t : ℝ := 2 * (p.1 : ℝ)
      let rad : ℝ := (1 - t) * r_in + t
      have ht0 : 0 ≤ t := mul_nonneg zero_le_two p.1.property.1
      have ht1 : t ≤ 1 := by dsimp [t]; linarith
      have hradPos : 0 < rad := by
        dsimp [rad]
        have h1 : 0 ≤ (1 - t) * r_in := mul_nonneg (sub_nonneg.mpr ht1) hrin_pos.le
        by_cases h0 : t = 0
        · rw [h0]; linarith
        · have hp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0); linarith
      have hradLe : rad ≤ 1 := by
        dsimp [rad]
        have h1 : (1 - t) * r_in ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hrin_lt.le (sub_nonneg.mpr ht1)
        linarith
      have hzNZ : rad • p.2.val ≠ 0 := smul_ne_zero hradPos.ne' (hSΩ p.2.property)
      have hzNorm : ‖rad • p.2.val‖ = rad := by
        rw [norm_smul, Real.norm_of_nonneg hradPos.le, mem_sphere_zero_iff_norm.mp p.2.property, mul_one]
      refine ⟨?_, (hOradSub (haO hzNZ)).1⟩
      by_cases hlt1 : rad < 1
      · have hs := haSide (rad • p.2.val) hzNZ (hzNorm.symm ▸ hlt1)
        cases hm : mode
        · simp only [coreSide, hm] at hs
          simp only [isSub, hm, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
          change a (rad • p.2.val) ∉ interior X
          exact fun hI => hs (interior_subset hI)
        · simp only [coreSide, hm] at hs
          simp only [isSub, hm, decide_true, ↓reduceIte]
          change a (rad • p.2.val) ∈ X
          exact interior_subset hs
      · have h1 : rad = 1 := le_antisymm hradLe (le_of_not_gt hlt1)
        have hFr : a (rad • p.2.val) ∈ frontier X := by
          rw [h1, one_smul, haC p.2.property]; exact G.germ.on_level p.2.property
        cases hm : mode
        · simp only [isSub, hm, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hFr.2
        · simp only [isSub, hm, decide_true, ↓reduceIte]; exact (neat_isClosed N).frontier_subset hFr
    · rw [dif_neg ht]
      have h1 := hHCl (⟨2 * (p.1 : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.mpr ⟨(not_le.mp ht).le, p.1.property.2⟩⟩, p.2)
      change (if isSub then H_null _ ∈ X else H_null _ ∈ (interior X)ᶜ) ∧ H_null _ ∈ B
      cases hm : mode <;> simpa only [isSub, hm, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte] using h1
  have hfaSide (q : CollarSphere) : if isSub then fa q ∈ interior X else fa q ∈ Xᶜ := by
    have hzNZ : r_in • q.val ≠ 0 := smul_ne_zero hrin_pos.ne' (hSΩ q.property)
    have hzNorm : ‖r_in • q.val‖ = r_in := by
      rw [norm_smul, Real.norm_of_nonneg hrin_pos.le, mem_sphere_zero_iff_norm.mp q.property, mul_one]
    have hs := haSide (r_in • q.val) hzNZ (hzNorm.symm ▸ hrin_lt)
    change if isSub then a (r_in • q.val) ∈ interior X else a (r_in • q.val) ∈ Xᶜ
    cases hm : mode <;> simpa only [isSub, hm, coreSide, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte] using hs
  have hfaInt (q : CollarSphere) : fa q ∈ interiorStratum U :=
    (hOradSub (haO (smul_ne_zero hrin_pos.ne' (hSΩ q.property)))).2
  obtain ⟨p₁, H', hH'0, hH'1, hH'Mem⟩ :=
    collar_push_nullhomotopy N hB isSub hfaSide hfaInt H_all.toContinuousMap H_all.apply_zero H_all.apply_one hHAllSide
  let V_core : Set (W U) := B ∩ interiorStratum U ∩ coreSide X mode
  have hH'Core (z : unitInterval × CollarSphere) : H' z ∈ V_core := by
    refine ⟨(hH'Mem z).2, ?_⟩
    cases hm : mode <;> simpa only [isSub, hm, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, coreSide] using (hH'Mem z).1
  let faV : C(CollarSphere, V_core) := ⟨fun q => ⟨fa q, hH'0 q ▸ hH'Core (0, q)⟩, fa.continuous.subtype_mk _⟩
  let qBase : CollarSphere := ⟨WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]⟩
  let H'V : faV.Homotopy (ContinuousMap.const CollarSphere ⟨p₁, hH'1 qBase ▸ hH'Core (1, qBase)⟩) :=
    { toFun := fun z => ⟨H' z, hH'Core z⟩, continuous_toFun := H'.continuous.subtype_mk _,
      map_zero_left := fun q => Subtype.ext (hH'0 q), map_one_left := fun q => Subtype.ext (hH'1 q) }
  obtain ⟨F_fill, hF_fill⟩ := fill_collar_sphere_of_homotopy H'V
  let seed : Disk 2 → W U := fun z =>
    if hz : ‖z‖ ≤ r_in then
      (F_fill ⟨r_in⁻¹ • z, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrin_pos.le)]
        simpa [inv_mul_cancel₀ hrin_pos.ne'] using mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hrin_pos.le)⟩).val
    else a z
  have hSeedIn (z : Disk 2) (hz : ‖z‖ ≤ r_in) : seed z ∈ V_core := by
    dsimp [seed]; rw [dif_pos hz]; exact (F_fill _).property
  have hSeedOut (z : Disk 2) (hz : r_in < ‖z‖) : seed z = a z := by
    dsimp [seed]; rw [dif_neg (not_le.mpr hz)]
  have hSeedEq (z : Disk 2) (hz : ‖z‖ = r_in) : seed z = a z := by
    dsimp [seed]; rw [dif_pos hz.le]
    let q : CollarSphere := ⟨r_in⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrin_pos.le), hz, inv_mul_cancel₀ hrin_pos.ne'])⟩
    have h1 := congrArg Subtype.val (hF_fill q)
    change (F_fill ⟨r_in⁻¹ • z, _⟩).val = a (r_in • (r_in⁻¹ • z)) at h1
    rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul] at h1; exact h1
  have hSeedCont : Continuous seed := by
    let S₁ : Set (Disk 2) := {z | ‖z‖ ≤ r_in}
    let S₂ : Set (Disk 2) := {z | r_in ≤ ‖z‖}
    have hOn1 : ContinuousOn seed S₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      let sc : S₁ → DGP.DiskDomain (Disk 2) := fun z => ⟨r_in⁻¹ • z.val, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrin_pos.le)]
        simpa [inv_mul_cancel₀ hrin_pos.ne'] using mul_le_mul_of_nonneg_left z.property (inv_nonneg.mpr hrin_pos.le)⟩
      have hsc : Continuous sc := Continuous.subtype_mk (by fun_prop) _
      exact (continuous_subtype_val.comp (F_fill.continuous.comp hsc)).congr fun z => by
        change (F_fill (sc z)).val = seed z.val; dsimp [seed]; rw [dif_pos (show ‖z.val‖ ≤ r_in from z.property)]
    have hOn2 : ContinuousOn seed S₂ :=
      (ha.continuousOn.mono fun z hz h0 => by
        have h : r_in ≤ 0 := by simpa [S₂, mem_singleton_iff.mp h0] using hz
        linarith).congr fun z hz => by
          by_cases he : ‖z‖ = r_in
          · exact hSeedEq z he
          · exact hSeedOut z (lt_of_le_of_ne hz (Ne.symm he))
    have hCov : S₁ ∪ S₂ = univ := eq_univ_of_forall fun z => le_total ‖z‖ r_in
    simpa only [hCov, continuousOn_univ] using
      hOn1.union_of_isClosed hOn2 (isClosed_Iic.preimage continuous_norm) (isClosed_Ici.preimage continuous_norm)
  have hOutSub : {x : Disk 2 | r_in < ‖x‖} ⊆ Ω := fun z hz h0 => by
    have : r_in < 0 := by simpa [mem_singleton_iff.mp h0] using hz
    linarith
  have hShellSub : closedBall (0 : Disk 2) 1 ∩ {x : Disk 2 | r_in < ‖x‖} ⊆ DGP.shell (Disk 2) r₀ :=
    fun z ⟨h1, h2⟩ => ⟨h1, (hrin_gt.trans h2).le⟩
  let dS : ℝ := if mode = .attach then d else -d
  let Q : InteriorDiskRequest B X N mode :=
    { seed := seed
      continuous := hSeedCont
      r := r_in
      r_nonneg := hrin_pos.le
      r_lt_one := hrin_lt
      support := hB
      band := fun z _ => by
        by_cases hz : ‖z‖ ≤ r_in
        · exact (hSeedIn z hz).1.1
        · rw [hSeedOut z (lt_of_not_ge hz)]; exact (hOradSub (haO (hOutSub (lt_of_not_ge hz)))).1
      stratum := fun z _ => by
        by_cases hz : ‖z‖ ≤ r_in
        · exact (hSeedIn z hz).1.2
        · rw [hSeedOut z (lt_of_not_ge hz)]; exact (hOradSub (haO (hOutSub (lt_of_not_ge hz)))).2
      attaching := fun z hz => by
        have h1 : r_in < ‖z‖ := by rw [mem_sphere_zero_iff_norm.mp hz]; exact hrin_lt
        rw [hSeedOut z h1, haC hz]; exact G.germ.on_level hz
      side := fun z hz => by
        by_cases hle : ‖z‖ ≤ r_in
        · exact (hSeedIn z hle).2
        · rw [hSeedOut z (lt_of_not_ge hle)]
          exact haSide z (hOutSub (lt_of_not_ge hle)) (mem_ball_zero_iff.mp hz)
      collar_smooth := (ha.mono hOutSub).congr fun z hz => hSeedOut z hz
      collar_inj := (hr₀Inj.mono hShellSub).congr (fun z hz => (hSeedOut z hz.2).symm)
      collar_rank := fun z hz => by
        have hOpen : IsOpen {x : Disk 2 | r_in < ‖x‖} := isOpen_lt continuous_const continuous_norm
        have hEv : seed =ᶠ[𝓝 z] a := by filter_upwards [hOpen.mem_nhds hz.2] with w hw; exact hSeedOut w hw
        rw [DGP.model_mfderiv_eq_of_eventuallyEq hEv]
        exact hr₀Rank z (hShellSub hz)
      collar_sign := fun z hz => by
        have h1 : r_in < ‖z‖ := by rw [mem_sphere_zero_iff_norm.mp hz]; exact hrin_lt
        have hOpen : IsOpen {x : Disk 2 | r_in < ‖x‖} := isOpen_lt continuous_const continuous_norm
        have hEv : N.ρ ∘ seed =ᶠ[𝓝 z] (fun w => collarClock dS w + N.c) := by
          filter_upwards [hOpen.mem_nhds h1] with w hw
          change N.ρ (seed w) = _; rw [hSeedOut w hw, haL w (hOutSub hw)]; ring
        have hFd : fderiv ℝ (N.ρ ∘ seed) z = fderiv ℝ (collarClock dS) z := by
          rw [hEv.fderiv_eq, (((collarClock_smooth dS).differentiable (by simp) z).hasFDerivAt.add_const N.c).fderiv]
        have hRad := collarClock_radial dS hz
        cases hm : mode
        · change 0 < (fderiv ℝ (N.ρ ∘ seed) z) z
          rw [hFd, hRad]; simp only [dS, hm, ↓reduceIte]; exact hd
        · change (fderiv ℝ (N.ρ ∘ seed) z) z < 0
          rw [hFd, hRad]; simp only [dS, hm, reduceCtorEq, ↓reduceIte]; linarith }
  refine ⟨Q, fun q => ?_, fun z hzr _ => ?_⟩
  · have h1 : r_in < ‖q.val‖ := by rw [mem_sphere_zero_iff_norm.mp q.property]; exact hrin_lt
    exact (hSeedOut q.val h1).trans (haC q.property)
  · change seed z ∈ O_rad; rw [hSeedOut z hzr]; exact haO (hOutSub hzr)

end Poincare4D.H1.Handle.I3W
