import I3WCollarNull
import I5XCollarAnnularMap
import I5XCollarShellStability
import I5XCollarPolar
import I5XPeriodicGerm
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

/-! ## Signed radial collar + avoided smooth embedded interior 2-handle site -/

private theorem signed_radial_candidate {B X V : Set (W U)} (N : NeatFrontier U X)
    (mode : Mode) (G : I5PeriodicEmbeddedRead N B) (hV : IsOpen V)
    (hGV : G.germ.read '' sphere 0 1 ⊆ V) :
    ∃ (d : ℝ) (a : Disk 2 → W U), 0 < d ∧
      ContMDiffOn 𝓘(ℝ, Disk 2) nativeModel ∞ a ({0} : Set (Disk 2))ᶜ ∧
      MapsTo a ({0} : Set (Disk 2))ᶜ V ∧
      EqOn a G.germ.read (sphere 0 1) ∧
      (∀ z ≠ 0, N.ρ (a z) = N.c + collarClock (if mode = .attach then d else -d) z) ∧
      (∀ z ∈ sphere (0 : Disk 2) 1, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel a z)) := by
  have hSComp : IsCompact (G.germ.read '' sphere (0 : Disk 2) 1) := by
    rw [G.germ_image]
    exact (G.period.comp Subtype.val).compact_of_continuous one_ne_zero
      (continuous_subtype_val.comp G.smooth.continuous)
  have hSFr : G.germ.read '' sphere (0 : Disk 2) 1 ⊆ frontier X := by
    rintro _ ⟨z, hz, rfl⟩; exact G.germ.on_level hz
  obtain ⟨O, ε, F, hO, hCO, hε, hFs, hF₀, hFL, hFV⟩ :=
    DGP.compact_native_level_window N hSComp (hSFr.trans N.frontier_subset) hV hGV
  let d : ℝ := ε / 2
  have hd : 0 < d := half_pos hε
  let dS : ℝ := if mode = .attach then d else -d
  have hdS_abs : |dS| = d := by cases mode <;> simp [dS, abs_of_pos hd]
  have hdS_ne : dS ≠ 0 := by cases mode <;> simp [dS, hd.ne']
  let Ω : Set (Disk 2) := ({0} : Set (Disk 2))ᶜ
  let b := G.germ.read ∘ collarDirection
  let q := fun z : Disk 2 => (b z, collarClock dS z)
  let a := F ∘ q
  have hDirS : MapsTo collarDirection Ω (sphere (0 : Disk 2) 1) := fun _ hz => collarDirection_mem_sphere hz
  have hDirNZ : MapsTo collarDirection Ω Ω := fun z hz h0 => by
    have hn := mem_sphere_zero_iff_norm.mp (collarDirection_mem_sphere hz)
    simp [mem_singleton_iff.mp h0] at hn
  have hb : ContMDiffOn 𝓘(ℝ, Disk 2) nativeModel ∞ b Ω :=
    G.germ.smooth.comp collarDirection_smooth.contMDiffOn hDirNZ
  have hq : ContMDiffOn 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) ∞ q Ω :=
    hb.prodMk (collarClock_smooth dS).contMDiff.contMDiffOn
  have hbo {z : Disk 2} (hz : z ≠ 0) : b z ∈ O :=
    hCO (mem_image_of_mem _ (collarDirection_mem_sphere hz))
  have ht (z : Disk 2) : collarClock dS z ∈ Ioo (-ε) ε := by
    have h1 : |collarClock dS z| ≤ d := by
      have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
      have hdiv : |(‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)| ≤ 1 := by
        rw [abs_le]; constructor
        · exact (le_div_iff₀ hpos).mpr (by nlinarith [sq_nonneg ‖z‖])
        · exact (div_le_iff₀ hpos).mpr (by linarith)
      change |dS * ((‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1))| ≤ d
      rw [abs_mul, hdS_abs]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv hd.le
    exact abs_lt.mp (h1.trans_lt (by dsimp [d]; linarith))
  have hm : MapsTo q Ω (O ×ˢ Ioo (-ε) ε) := fun z hz => ⟨hbo hz, ht z⟩
  have ha : ContMDiffOn 𝓘(ℝ, Disk 2) nativeModel ∞ a Ω := hFs.comp hq hm
  have hLevel (z : Disk 2) (hz : z ≠ 0) : N.ρ (a z) = N.c + collarClock dS z := by
    have hzF := G.germ.on_level (collarDirection_mem_sphere hz)
    have he := hFL (b z) (hbo hz) (collarClock dS z) (ht z)
    rw [show N.ρ (b z) = N.c from N.frontier_subset hzF] at he; exact he
  have hsnonzero {z : Disk 2} (hz : z ∈ sphere (0 : Disk 2) 1) : z ≠ 0 := fun e => by
    have h := mem_sphere_zero_iff_norm.mp hz; simp [e] at h
  refine ⟨d, a, hd, ha, hFV.comp hm, ?_, hLevel, ?_⟩
  · intro z hz
    change F (b z, collarClock dS z) = G.germ.read z
    rw [(collarClock_eq_zero_iff hdS_ne).mpr hz, hF₀ _ (hbo (hsnonzero hz))]
    change G.germ.read (collarDirection z) = _; rw [collarDirection_eq_self hz]
  · intro z hz
    let D := mfderiv 𝓘(ℝ, Disk 2) nativeModel a z
    have hz₀ : z ≠ 0 := hsnonzero hz
    have hp : IsOpen Ω := isOpen_compl_singleton
    have hn := hp.mem_nhds (show z ∈ Ω from hz₀)
    have haD := ((ha z hz₀).contMDiffAt hn).mdifferentiableAt (by simp)
    have hbD := ((hb z hz₀).contMDiffAt hn).mdifferentiableAt (by simp)
    have hqD := ((hq z hz₀).contMDiffAt hn).mdifferentiableAt (by simp)
    have hqO : q z ∈ O ×ˢ Ioo (-ε) ε := hm hz₀
    have hFD := ((hFs _ hqO).contMDiffAt ((hO.prod isOpen_Ioo).mem_nhds hqO)).mdifferentiableAt (by simp)
    have hcD := (collarClock_smooth dS).contMDiff.mdifferentiableAt (by simp) (x := z)
    have hScalar : (N.ρ ∘ a) =ᶠ[𝓝 z] (fun w => collarClock dS w + N.c) := by
      filter_upwards [hn] with w hw; exact (hLevel w hw).trans (add_comm _ _)
    have hDScalar := mfderiv_comp z (N.smooth.mdifferentiableAt (by simp)) haD
    rw [mfderiv_eq_fderiv, hScalar.fderiv_eq,
      (((collarClock_smooth dS).differentiable (by simp) z).hasFDerivAt.add_const N.c).fderiv] at hDScalar
    have hkernel (v : Disk 2) (hv : D v = 0) : v = 0 := by
      have hcv : fderiv ℝ (collarClock dS) z v = 0 := by
        have h := DFunLike.congr_fun hDScalar v
        change _ = (mfderiv nativeModel 𝓘(ℝ) N.ρ (a z)) (D v) at h
        rwa [hv, map_zero] at h
      have hvT : fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z v = 0 := by
        rw [collarClock_fderiv_at_sphere dS hz] at hcv
        change (dS / 2) * fderiv ℝ (fun w : Disk 2 => ‖w‖ ^ 2) z v = 0 at hcv
        exact (mul_eq_zero.mp hcv).resolve_left (div_ne_zero hdS_ne two_ne_zero)
      let q₀ := fun w : Disk 2 => (b w, (0 : ℝ))
      have hqq : q z = q₀ z := Prod.ext rfl ((collarClock_eq_zero_iff hdS_ne).mpr hz)
      have hq₀D : MDifferentiableAt 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) q₀ z := hbD.prodMk mdifferentiableAt_const
      have hqEq : mfderiv 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) q z v =
          mfderiv 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) q₀ z v := by
        change mfderiv 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) (fun w => (b w, collarClock dS w)) z v =
          mfderiv 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) (fun w => (b w, (0 : ℝ))) z v
        rw [mfderiv_prodMk hbD hcD, mfderiv_prodMk hbD mdifferentiableAt_const, mfderiv_eq_fderiv, mfderiv_const]
        exact Prod.ext rfl hcv
      have hFComp := mfderiv_comp z hFD hqD
      have hF0Comp := mfderiv_comp z (hqq ▸ hFD) hq₀D
      have he : (F ∘ q₀) =ᶠ[𝓝 z] b := by filter_upwards [hn] with w hw; exact hF₀ (b w) (hbo hw)
      have hbzero : mfderiv 𝓘(ℝ, Disk 2) nativeModel b z v = 0 := by
        have heD := DGP.model_mfderiv_eq_of_eventuallyEq (I := 𝓘(ℝ, Disk 2)) (J := nativeModel) he
        rw [← heD, hF0Comp]
        have hh := DFunLike.congr_fun hFComp v
        change D v = (mfderiv (nativeModel.prod 𝓘(ℝ)) nativeModel F (q z))
          (mfderiv 𝓘(ℝ, Disk 2) (nativeModel.prod 𝓘(ℝ)) q z v) at hh
        rw [hv, hqq] at hh
        exact (hh.trans (congrArg (fun t => (mfderiv (nativeModel.prod 𝓘(ℝ)) nativeModel F (q₀ z)) t) hqEq)).symm
      have hdDir := ((collarDirection_smooth z hz₀).contDiffAt hn).differentiableAt (by simp)
      have hGmD := ((G.germ.smooth z hz₀).contMDiffAt hn).mdifferentiableAt (by simp)
      have hDb := mfderiv_comp z (collarDirection_eq_self hz ▸ hGmD) hdDir.mdifferentiableAt
      change mfderiv 𝓘(ℝ, Disk 2) nativeModel (G.germ.read ∘ collarDirection) z v = 0 at hbzero
      rw [hDb, mfderiv_eq_fderiv] at hbzero
      change mfderiv 𝓘(ℝ, Disk 2) nativeModel G.germ.read (collarDirection z) (fderiv ℝ collarDirection z v) = 0 at hbzero
      rw [collarDirection_tangent_derivative hz hvT, collarDirection_eq_self hz] at hbzero
      exact G.germ.tangent z hz v hvT hbzero
    intro v w hvw
    exact sub_eq_zero.mp (hkernel (v - w) (by rw [map_sub]; exact sub_eq_zero.mpr hvw))

/-- Construct an `InteriorDiskRequest B X N mode` with boundary `G.germ.read|_{sphere 0 1}`,
whose outer shell `{r < ‖z‖ ≤ 1}` lies inside `O_rad`. -/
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
  obtain ⟨r₀, hr₀, hr₀lt, hr₀Ω, hr₀Inj, hr₀Rank⟩ :=
    collar_shell_rank_inj isOpen_compl_singleton ha hSΩ hSI (G.germ.injOn.congr haC.symm) haR
  let r_in : ℝ := (r₀ + 1) / 2
  have hrin_gt : r₀ < r_in := by dsimp [r_in]; linarith
  have hrin_lt : r_in < 1 := by dsimp [r_in]; linarith
  have hrin_pos : 0 < r_in := hr₀.trans hrin_gt
  have haSide (z : Disk 2) (hz0 : z ≠ 0) (hzlt : ‖z‖ < 1) : a z ∈ coreSide X mode := by
    have hL := haL z hz0
    have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
    have hneg : (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) < 0 := div_neg_of_neg_of_pos (by nlinarith [norm_nonneg z]) hpos
    cases hm : mode
    · simp only [hm, ↓reduceIte] at hL
      have hlt : N.ρ (a z) < N.c := by rw [hL]; unfold collarClock; nlinarith
      intro hX; exact not_lt_of_ge ((Set.ext_iff.mp N.eq _).mp hX) hlt
    · simp only [hm, reduceCtorEq, ↓reduceIte] at hL
      have hgt : N.c < N.ρ (a z) := by rw [hL]; unfold collarClock; nlinarith
      exact (neat_interior_eq N).symm.subset hgt
  let fa : C(CollarSphere, W U) :=
    ⟨fun q => a (r_in • q.val),
     ha.continuousOn.comp_continuous (continuous_const.smul continuous_subtype_val) (fun q => by
       exact smul_ne_zero hrin_pos.ne' (hSΩ q.property))⟩
  let gG : C(CollarSphere, W U) := ⟨fun q => G.germ.read q.val,
    (G.germ.smooth.continuousOn.comp_continuous continuous_subtype_val hSΩ)⟩
  let H_rad : fa.Homotopy gG :=
    { toFun := fun p => a (((1 - (p.1 : ℝ)) * r_in + (p.1 : ℝ)) • p.2.val)
      continuous_toFun := ha.continuousOn.comp_continuous
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
          (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd))
        (fun p => by
          have hrp : 0 < (1 - (p.1 : ℝ)) * r_in + (p.1 : ℝ) := by nlinarith [p.1.property.1, p.1.property.2, hrin_pos]
          exact smul_ne_zero hrp.ne' (hSΩ p.2.property))
      map_zero_left := fun q => by simp [fa]
      map_one_left := fun q => by simp [gG]; exact haC q.property }
  let H_c : gG.Homotopy (ContinuousMap.const CollarSphere p₀) :=
    { toFun := H_null, continuous_toFun := H_null.continuous, map_zero_left := hH0, map_one_left := hH1 }
  let H_all := H_rad.trans H_c
  let isSub : Bool := decide (mode = .subtract)
  have hHAllSide (p : unitInterval × CollarSphere) :
      (if isSub then H_all p ∈ X else H_all p ∈ (interior X)ᶜ) ∧ H_all p ∈ B := by
    rw [ContinuousMap.Homotopy.trans_apply]; split_ifs with ht
    · let t : ℝ := 2 * (p.1 : ℝ)
      let rad : ℝ := (1 - t) * r_in + t
      have hradPos : 0 < rad := by dsimp [rad, t]; nlinarith [p.1.property.1, hrin_pos, hrin_lt]
      have hradLe : rad ≤ 1 := by dsimp [rad, t]; nlinarith [p.1.property.1, hrin_lt]
      have hzNZ : rad • p.2.val ≠ 0 := smul_ne_zero hradPos.ne' (hSΩ p.2.property)
      have hzNorm : ‖rad • p.2.val‖ = rad := by
        rw [norm_smul, Real.norm_of_nonneg hradPos.le, mem_sphere_zero_iff_norm.mp p.2.property, mul_one]
      refine ⟨?_, (hOradSub (haO hzNZ)).1⟩
      by_cases hlt1 : rad < 1
      · have hs := haSide (rad • p.2.val) hzNZ (hzNorm.symm ▸ hlt1)
        cases hm : mode
        · simp only [isSub, hm, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact fun hI => hs (interior_subset hI)
        · simp only [isSub, hm, decide_true, ↓reduceIte]; exact interior_subset hs
      · have h1 : rad = 1 := le_antisymm hradLe (le_of_not_gt hlt1)
        have hFr : a (rad • p.2.val) ∈ frontier X := by
          rw [h1, one_smul, haC p.2.property]; exact G.germ.on_level p.2.property
        cases hm : mode
        · simp only [isSub, hm, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hFr.2
        · simp only [isSub, hm, decide_true, ↓reduceIte]; exact (neat_isClosed N).frontier_subset hFr
    · cases hm : mode <;> simpa only [isSub, hm, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte] using hHCl _
  have hfaSide (q : CollarSphere) : if isSub then fa q ∈ interior X else fa q ∈ Xᶜ := by
    have hzNZ : r_in • q.val ≠ 0 := smul_ne_zero hrin_pos.ne' (hSΩ q.property)
    have hzNorm : ‖r_in • q.val‖ = r_in := by
      rw [norm_smul, Real.norm_of_nonneg hrin_pos.le, mem_sphere_zero_iff_norm.mp q.property, mul_one]
    have hs := haSide (r_in • q.val) hzNZ (hzNorm.symm ▸ hrin_lt)
    cases hm : mode <;> simpa only [isSub, hm, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte] using hs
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
      have hsc : Continuous sc := (continuous_const.smul continuous_subtype_val).subtype_mk _
      exact (continuous_subtype_val.comp (F_fill.continuous.comp hsc)).congr fun z => by
        change (F_fill (sc z)).val = seed z.val; dsimp [seed]; rw [dif_pos z.property]
    have hOn2 : ContinuousOn seed S₂ :=
      (ha.continuousOn.mono fun z hz h0 => by
        have h : r_in ≤ 0 := by simpa [mem_singleton_iff.mp h0] using hz
        linarith).congr fun z hz => by
          by_cases he : ‖z‖ = r_in
          · exact hSeedEq z he
          · exact hSeedOut z (lt_of_le_of_ne hz (Ne.symm he))
    have hCov : S₁ ∪ S₂ = univ := eq_univ_of_forall fun z => le_total _ _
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
        cases hm : mode <;> simp only [Transverse, hFd, collarClock_radial dS hz, dS, hm, reduceCtorEq, ↓reduceIte]
        · exact hd
        · linarith }
  refine ⟨Q, fun q => ?_, fun z hzr _ => ?_⟩
  · have h1 : r_in < ‖q.val‖ := by rw [mem_sphere_zero_iff_norm.mp q.property]; exact hrin_lt
    exact (hSeedOut q.val h1).trans (haC q.property)
  · rw [hSeedOut z hzr]; exact haO (hOutSub hzr)

end Poincare4D.H1.Handle.I3W
