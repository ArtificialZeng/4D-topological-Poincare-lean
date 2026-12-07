import Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1A_SymContractionModel4D

/-!
# Swarm V5 Seal (Part 1C) — Countable Parametric Sard Normal-Shift Engine for Framed 2-Spheres

Wraps `measure_zero_bad_normal_shift_local` and `sphere_framing_uniform_local_inj`
(`BKKPR15_16GlobalProp16Unconditional4D`) over compact `SphereS2` to select constant normal shifts
`v ∈ ClosedD2` (`0 < ‖v‖ < η`) avoiding ANY countable family of smooth 2D bad transversality sets,
ANY countable obstacle point set `Z ⊆ M`, and ANY countable set of forbidden offsets `B_off ⊆ Euc 2`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section CountableSardSphere

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- **Single-Target Measure-Zero Bad Constant Shifts for a Framed 2-Sphere**:
For any regular `G : CInfFramedSphere M K` and any smooth 2D surface `g : Euc 2 → M` on open `V`,
there exists `η₁ > 0` such that the set of constant normal shifts `c ∈ ball 0 η₁` where
`G.parallelPushoff c` fails to be transverse to `g` on `SphereS2 × V` has Lebesgue measure `0`. -/
lemma swarmV5_sphere_bad_transverse_measure_zero
    (G : CInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    {g : Euc 2 → M} {V : Set (Euc 2)} (hV : IsOpen V)
    (hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 ∧
      MeasureTheory.volume
        {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) η₁ ∧
          ∃ (x : SphereS2) (y : Euc 2), y ∈ V ∧
            G.extMap (x.1, c) = g y ∧
            ¬ IsManifoldTransverseAt 4
              (fun u => G.extMap (sphereLocalParam4D x u, c)) g (sphereLocalCoord4D x) y} = 0 := by
  classical
  have ⟨hbijP, hbijM⟩ := sphere_hemi_framed_bijective_fderiv G hG_bij
  let FP : Euc4 → M := fun z => G.extMap (sphereS2HemispherePlus (euc4FstCLM z), euc4SndCLM z)
  let FM : Euc4 → M := fun z => G.extMap (sphereS2HemisphereMinusOriented (euc4FstCLM z), euc4SndCLM z)
  have hFP : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ FP :=
    G.contMDiff_extMap.comp
      ((contDiff_sphereS2HemispherePlus.comp euc4FstCLM.contDiff).prodMk
        euc4SndCLM.contDiff).contMDiff
  have hFM : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ FM :=
    G.contMDiff_extMap.comp
      ((contDiff_sphereS2HemisphereMinusOriented.comp euc4FstCLM.contDiff).prodMk
        euc4SndCLM.contDiff).contMDiff
  have hvol_ball : ∀ (F : Euc4 → M), ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F →
      (∀ u ∈ Metric.closedBall (0 : Euc 2) 2, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (u, 0))) ∘ F) (euc2ProdToEuc4 (u, 0)))) →
      ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
        MeasureTheory.volume {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) η₀ ∧
          ∃ u ∈ Metric.closedBall (0 : Euc 2) 2, ∃ y ∈ V,
            F (euc2ProdToEuc4 (u, c)) = g y ∧
            ¬ IsManifoldTransverseAt 4 (fun w => F (euc2ProdToEuc4 (w, c))) g u y} = 0 := by
    intro F hF hFbij
    choose r_u η_u hr_u hη_u hvol_u using fun u : Metric.closedBall (0 : Euc 2) 2 =>
      measure_zero_bad_normal_shift_local hF u.1 (hFbij u.1 u.2) hV hg_sm
    obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : Euc 2) 2).elim_finite_subcover
      (fun u : Metric.closedBall (0 : Euc 2) 2 => Metric.ball u.1 (r_u u))
      (fun _ => Metric.isOpen_ball)
      (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr_u ⟨u, hu⟩)⟩)
    let η₀ : ℝ := s.fold min 1 η_u
    have hη₀_pos : 0 < η₀ := by
      have h : ∀ t : Finset (Metric.closedBall (0 : Euc 2) 2), 0 < t.fold min 1 η_u := fun t => by
        induction t using Finset.induction with
        | empty => simp
        | insert a t _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hη_u a) ih
      exact h s
    have hη₀_le1 : η₀ ≤ 1 := by
      have h : ∀ t : Finset (Metric.closedBall (0 : Euc 2) 2), t.fold min 1 η_u ≤ 1 := fun t => by
        induction t using Finset.induction with
        | empty => simp
        | insert a t _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
      exact h s
    have hη₀_le_u : ∀ a ∈ s, η₀ ≤ η_u a := fun a ha => by
      have h : ∀ t : Finset (Metric.closedBall (0 : Euc 2) 2), a ∈ t → t.fold min 1 η_u ≤ η_u a := fun t => by
        induction t using Finset.induction with
        | empty => intro h; exact False.elim (Finset.notMem_empty _ h)
        | insert b t _ ih =>
          intro hm; rw [Finset.fold_insert_idem]
          rcases Finset.mem_insert.mp hm with rfl | ht
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih ht)
      exact h s ha
    refine ⟨η₀, hη₀_pos, hη₀_le1, MeasureTheory.measure_mono_null ?_
      ((MeasureTheory.measure_biUnion_null_iff s.countable_toSet).mpr fun a _ => hvol_u a)⟩
    rintro c ⟨hc, u, hu, y, hyV, hEq, hntr⟩
    obtain ⟨a, ha_s, hu_a⟩ := Set.mem_iUnion₂.mp (hs hu)
    exact Set.mem_iUnion₂.mpr ⟨a, ha_s, Metric.ball_subset_ball (hη₀_le_u a ha_s) hc, u, hu_a, y, hyV, hEq, hntr⟩
  obtain ⟨ηP, hηP_pos, hηP_le1, hvolP⟩ := hvol_ball FP hFP fun u _ => by
    simpa [FP, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hbijP u
  obtain ⟨ηM, hηM_pos, hηM_le1, hvolM⟩ := hvol_ball FM hFM fun u _ => by
    simpa [FM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hbijM u
  refine ⟨min ηP ηM, lt_min hηP_pos hηM_pos, (min_le_left _ _).trans hηP_le1,
    MeasureTheory.measure_mono_null ?_ (MeasureTheory.measure_union_null hvolP hvolM)⟩
  rintro c ⟨hc, x, y, hyV, hEq, hntr⟩
  have hu_le2 : sphereLocalCoord4D x ∈ Metric.closedBall (0 : Euc 2) 2 := by
    have h1 := sphereLocalCoord4D_norm_le_one x
    rw [mem_closedBall_zero_iff]; linarith
  by_cases hx2 : 0 ≤ x.1 2
  · left
    refine ⟨Metric.ball_subset_ball (min_le_left _ _) hc, sphereLocalCoord4D x, hu_le2, y, hyV, ?_, ?_⟩
    · have hparam : sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := sphereLocalParam4D_sphereLocalCoord4D x
      have hx_eq : sphereS2HemispherePlus (sphereLocalCoord4D x) = x.1 := by
        simpa [sphereLocalParam4D, hx2] using hparam
      dsimp only [FP, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hx_eq]; exact hEq
    · have hfun : (fun w => FP (euc2ProdToEuc4 (w, c))) =
          (fun w => G.extMap (sphereLocalParam4D x w, c)) := by
        funext w
        dsimp only [FP, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        simp [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D, hx2]
      rwa [hfun]
  · right
    refine ⟨Metric.ball_subset_ball (min_le_right _ _) hc, sphereLocalCoord4D x, hu_le2, y, hyV, ?_, ?_⟩
    · have hparam : sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := sphereLocalParam4D_sphereLocalCoord4D x
      have hx_eq : sphereS2HemisphereMinusOriented (sphereLocalCoord4D x) = x.1 := by
        simpa [sphereLocalParam4D, hx2] using hparam
      dsimp only [FM, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hx_eq]; exact hEq
    · have hfun : (fun w => FM (euc2ProdToEuc4 (w, c))) =
          (fun w => G.extMap (sphereLocalParam4D x w, c)) := by
        funext w
        dsimp only [FM, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        simp [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D, hx2]
      rwa [hfun]

/-- **Single-Point Measure-Zero Avoidance for a Framed 2-Sphere**:
For any regular `G : CInfFramedSphere M K`, there exists a uniform radius `η₁ > 0` such that
for EVERY point `q : M`, `{c ∈ ball 0 η₁ | ∃ x : SphereS2, G.extMap (x.1, c) = q}` is finite
(hence Lebesgue measure `0`). -/
lemma swarmV5_sphere_avoid_point_measure_zero
    (G : CInfFramedSphere M K)
    (_hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 ∧
      ∀ q : M, MeasureTheory.volume
        {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) η₁ ∧ ∃ x : SphereS2, G.extMap (x.1, c) = q} = 0 := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨δ_inj, ε_inj, hδ_pos, hε_pos, _, hinj⟩ := sphere_framing_uniform_local_inj G
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : SphereS2 => Metric.ball x (δ_inj / 2))
    (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hδ_pos)⟩)
  refine ⟨min ε_inj 1, lt_min hε_pos zero_lt_one, min_le_right _ _, fun q => ?_⟩
  have hfin : ({c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) (min ε_inj 1) ∧
      ∃ x : SphereS2, G.extMap (x.1, c) = q}).Finite := by
    have hsub : {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) (min ε_inj 1) ∧
        ∃ x : SphereS2, G.extMap (x.1, c) = q} ⊆
        ⋃ a ∈ s, {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) (min ε_inj 1) ∧
          ∃ x ∈ Metric.ball a (δ_inj / 2), G.extMap (x.1, c) = q} := by
      rintro c ⟨hc, x, hx⟩
      obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      exact Set.mem_iUnion₂.mpr ⟨a, ha, hc, x, hxa, hx⟩
    refine (s.finite_toSet.biUnion fun a _ => ?_).subset hsub
    refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ => ?_
    obtain ⟨hc1, x₁, hx1a, hEq1⟩ := hc₁
    obtain ⟨hc2, x₂, hx2a, hEq2⟩ := hc₂
    have hc1_lt : ‖c₁‖ < ε_inj := (mem_ball_zero_iff.mp hc1).trans_le (min_le_left _ _)
    have hc2_lt : ‖c₂‖ < ε_inj := (mem_ball_zero_iff.mp hc2).trans_le (min_le_left _ _)
    have hdx : ‖(x₁ : Euc 3) - (x₂ : Euc 3)‖ < δ_inj := by
      have h : dist x₁ x₂ < δ_inj := (dist_triangle x₁ a x₂).trans_lt
        (by rw [dist_comm a x₂]; linarith [Metric.mem_ball.mp hx1a, Metric.mem_ball.mp hx2a])
      simpa [Subtype.dist_eq, dist_eq_norm] using h
    by_contra hne
    exact hinj x₁ x₂ c₁ c₂ hdx hc1_lt hc2_lt (Or.inr hne) (hEq1.trans hEq2.symm)
  exact hfin.measure_zero MeasureTheory.volume

/-- **Countable Parametric Sard Constant Push-Off Selector (`swarmV5_exists_generic_sphere_pushoff`)**:
Given a regular `G : CInfFramedSphere M K`, ANY `η > 0` (`η ≤ 1`), ANY countable family of smooth
2D surfaces `g : α → Euc 2 → M` on open `V : α → Set (Euc 2)`, ANY countable set of forbidden
points `Z ⊆ M`, and ANY countable set of forbidden offsets `B_off ⊆ Euc 2`, there exists a
constant normal shift `v : ClosedD2` with `0 < ‖v.1‖ < η`, `v.1 ∉ B_off`, such that
`G.parallelPushoff v` is simultaneously:
1. transverse to EVERY `g a` on `SphereS2 × V a`, AND
2. disjoint from `Z` everywhere on `SphereS2`! -/
theorem swarmV5_exists_generic_sphere_pushoff
    (G : CInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    {α : Type*} [Countable α]
    {V : α → Set (Euc 2)} {g : α → Euc 2 → M}
    (hV : ∀ a, IsOpen (V a))
    (hg : ∀ a, ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (g a) (V a))
    {Z : Set M} (hZ_cnt : Z.Countable)
    {B_off : Set (Euc 2)} (hB_cnt : B_off.Countable)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ v : ClosedD2, v.1 ≠ 0 ∧ ‖v.1‖ < η ∧ v.1 ∉ B_off ∧
      (∀ (a : α) (x : SphereS2) (y : Euc 2), y ∈ V a →
        IsManifoldTransverseAt 4
          (fun u => G.extMap (sphereLocalParam4D x u, v.1)) (g a) (sphereLocalCoord4D x) y) ∧
      (∀ x : SphereS2, G.parallelPushoff v x ∉ Z) := by
  classical
  obtain ⟨η_pt, hηpt_pos, _, hvol_pt⟩ := swarmV5_sphere_avoid_point_measure_zero G hG_bij
  let η₀ : ℝ := min η η_pt
  have hη₀_pos : 0 < η₀ := lt_min hη hηpt_pos
  have hη₀_le1 : η₀ ≤ 1 := (min_le_left _ _).trans hη1
  have hloc_a : ∀ (a : α) (c₀ : Euc 2), c₀ ∈ Metric.ball (0 : Euc 2) η₀ →
      ∃ r : ℝ, 0 < r ∧ MeasureTheory.volume
        {c : Euc 2 | c ∈ Metric.ball c₀ r ∧
          ∃ (x : SphereS2) (y : Euc 2), y ∈ V a ∧
            G.extMap (x.1, c) = g a y ∧
            ¬ IsManifoldTransverseAt 4
              (fun u => G.extMap (sphereLocalParam4D x u, c)) (g a) (sphereLocalCoord4D x) y} = 0 := by
    intro a c₀ hc₀
    have hc₀_lt : ‖c₀‖ < η₀ := mem_ball_zero_iff.mp hc₀
    let δ : ℝ := (η₀ - ‖c₀‖) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hsub_closed : ∀ w : ClosedD2, c₀ + δ • w.1 ∈ ClosedD2 := fun w => by
      rw [mem_closedBall_zero_iff]
      calc ‖c₀ + δ • w.1‖ ≤ ‖c₀‖ + ‖δ • w.1‖ := norm_add_le _ _
        _ = ‖c₀‖ + δ * ‖w.1‖ := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
        _ ≤ ‖c₀‖ + δ * 1 := by nlinarith [mem_closedBall_zero_iff.mp w.2]
        _ ≤ 1 := by dsimp only [δ]; linarith
    let φ_sh : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 :=
      fun p => (p.1, ⟨c₀ + δ • p.2.1, hsub_closed p.2⟩)
    have hφ_sh_cont : Continuous φ_sh := by
      have h2 : Continuous (fun p : SphereS2 × ClosedD2 => c₀ + δ • p.2.1) := by fun_prop
      exact continuous_fst.prodMk (h2.subtype_mk fun p => hsub_closed p.2)
    let ψ_ext : Euc 3 × Euc 2 → Euc 3 × Euc 2 := fun p => (p.1, c₀ + δ • p.2)
    have hψ_ext_cd : ContDiff ℝ ∞ ψ_ext :=
      contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul δ))
    let G_c : CInfFramedSphere M K := {
      framing := ⟨fun p => G.framing (φ_sh p), G.framing.continuous.comp hφ_sh_cont⟩
      disjoint_K := G.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨φ_sh p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hUinj⟩ := G.locally_injective (φ_sh p)
        refine ⟨φ_sh ⁻¹' U, hφ_sh_cont.continuousAt.preimage_mem_nhds hU, fun q₁ h₁ q₂ h₂ hEq => ?_⟩
        have h := hUinj h₁ h₂ hEq
        have h1 : q₁.1 = q₂.1 := by simpa [φ_sh] using congrArg Prod.fst h
        have h2 : c₀ + δ • q₁.2.1 = c₀ + δ • q₂.2.1 := by
          simpa [φ_sh] using congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h
        exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) hδ_pos.ne' (add_left_cancel h2)))
      extMap := fun p => G.extMap (ψ_ext p)
      contMDiff_extMap := G.contMDiff_extMap.comp hψ_ext_cd.contMDiff
      extMap_eq := fun x v => G.extMap_eq x ⟨c₀ + δ • v.1, hsub_closed v⟩ }
    have hGc_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G_c.framing (x, v)) ∘ sphereLocalFramedMap4D G_c x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := fun x v => by
      let v' : ClosedD2 := ⟨c₀ + δ • v.1, hsub_closed v⟩
      let aff : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, c₀ + δ • (euc4ToEuc2Prod z).2)
      let L_aff : Euc4 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (δ • euc4SndCLM))
      have haff_fd : HasFDerivAt aff L_aff (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) := by
        have h1 : aff = fun z => euc2ProdToEuc4 (0, c₀) + L_aff z := by
          funext z; ext i; fin_cases i <;>
            simp [aff, L_aff, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM]
        rw [h1]
        simpa [zero_add] using (hasFDerivAt_const (euc2ProdToEuc4 ((0 : Euc 2), c₀))
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).fun_add L_aff.hasFDerivAt
      have hL_bij : Function.Bijective L_aff := by
        suffices hinj : Function.Injective L_aff.toLinearMap by
          exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
        intro z₁ z₂ h
        have h1 := congrArg euc4FstCLM h; have h2 := congrArg euc4SndCLM h
        simp only [ContinuousLinearMap.coe_coe, L_aff, euc4FstCLM, euc4SndCLM,
          euc2ProdToEuc4CLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
        have h2' := smul_right_injective (Euc 2) hδ_pos.ne' h2
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
        exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2')
      have hcomp_eq : (chartAt Euc4 (G_c.framing (x, v)) ∘ sphereLocalFramedMap4D G_c x) =
          (chartAt Euc4 (G.framing (x, v')) ∘ sphereLocalFramedMap4D G x) ∘ aff := by
        funext z
        change chartAt Euc4 (G.framing (x, v'))
          (G.extMap (ψ_ext (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) = _
        simp only [Function.comp_apply, sphereLocalFramedMap4D, aff, ψ_ext, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hG_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (G.framing (x, v')) ∘ sphereLocalFramedMap4D G x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1)) := by
        have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D G x) :=
          G.contMDiff_extMap.comp (((contDiff_sphereLocalParam4D_local x).comp contDiff_euc4ToEuc2Prod.fst).prodMk
            contDiff_euc4ToEuc2Prod.snd).contMDiff
        have hsrc : sphereLocalFramedMap4D G x (euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1)) ∈
            (chartAt Euc4 (G.framing (x, v'))).source := by
          have : sphereLocalFramedMap4D G x (euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1)) = G.framing (x, v') := by
            simp [sphereLocalFramedMap4D, sphereLocalParam4D_sphereLocalCoord4D, G.extMap_eq]
          rw [this]; exact mem_chart_source Euc4 _
        exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas _) hsrc).comp _ hsm.contMDiffAt)
      have ha : aff (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) = euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1) := by
        simp [aff, v']
      rw [hcomp_eq, fderiv_comp _ (by rw [ha]; exact hG_cd.differentiableAt (by simp))
        haff_fd.differentiableAt, haff_fd.fderiv, ha]
      exact (hG_bij x v').comp hL_bij
    obtain ⟨η₁, hη₁_pos, _, hvol1⟩ := swarmV5_sphere_bad_transverse_measure_zero G_c hGc_bij (hV a) (hg a)
    refine ⟨δ * η₁, mul_pos hδ_pos hη₁_pos, ?_⟩
    let S₁ : Set (Euc 2) := {w : Euc 2 | w ∈ Metric.ball (0 : Euc 2) η₁ ∧
      ∃ (x : SphereS2) (y : Euc 2), y ∈ V a ∧
        G_c.extMap (x.1, w) = g a y ∧
        ¬ IsManifoldTransverseAt 4
          (fun u => G_c.extMap (sphereLocalParam4D x u, w)) (g a) (sphereLocalCoord4D x) y}
    have hvol_img : MeasureTheory.volume ((fun w : Euc 2 => c₀ + δ • w) '' S₁) = 0 :=
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero MeasureTheory.volume
        (fun w _ => ((hasFDerivAt_const c₀ w).fun_add
          ((hasFDerivAt_id w).const_smul δ)).differentiableAt.differentiableWithinAt) hvol1
    refine MeasureTheory.measure_mono_null ?_ hvol_img
    rintro c ⟨hc, x, y, hyV, hEq, hntr⟩
    refine ⟨δ⁻¹ • (c - c₀), ⟨?_, x, y, hyV, ?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le),
        inv_mul_lt_iff₀ hδ_pos]
      simpa [Metric.mem_ball, dist_eq_norm] using hc
    · change G.extMap (x.1, c₀ + δ • (δ⁻¹ • (c - c₀))) = g a y
      rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul, add_sub_cancel]; exact hEq
    · have hfun : (fun u => G_c.extMap (sphereLocalParam4D x u, δ⁻¹ • (c - c₀))) =
          (fun u => G.extMap (sphereLocalParam4D x u, c)) := by
        funext u; change G.extMap (sphereLocalParam4D x u, c₀ + δ • (δ⁻¹ • (c - c₀))) = _
        rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul, add_sub_cancel]
      rwa [hfun]
    · dsimp only; rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul, add_sub_cancel]
  have hbad_a_zero : ∀ a : α, MeasureTheory.volume
      {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) η₀ ∧
        ∃ (x : SphereS2) (y : Euc 2), y ∈ V a ∧
          G.extMap (x.1, c) = g a y ∧
          ¬ IsManifoldTransverseAt 4
            (fun u => G.extMap (sphereLocalParam4D x u, c)) (g a) (sphereLocalCoord4D x) y} = 0 := by
    intro a
    choose r_c hr_pos hvol_c using fun c : Metric.ball (0 : Euc 2) η₀ => hloc_a a c.1 c.2
    obtain ⟨t, ht_cnt, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun c : Metric.ball (0 : Euc 2) η₀ => Metric.ball c.1 (r_c c)) (fun _ => Metric.isOpen_ball)
    refine MeasureTheory.measure_mono_null ?_
      ((MeasureTheory.measure_biUnion_null_iff ht_cnt).mpr fun c _ => hvol_c c)
    rintro c ⟨hc, x, y, hyV, hEq, hntr⟩
    have hc_in : c ∈ ⋃ d : Metric.ball (0 : Euc 2) η₀, Metric.ball d.1 (r_c d) :=
      Set.mem_iUnion.mpr ⟨⟨c, hc⟩, Metric.mem_ball_self (hr_pos ⟨c, hc⟩)⟩
    rw [← ht_cov] at hc_in
    obtain ⟨d, hd_t, hcd⟩ := Set.mem_iUnion₂.mp hc_in
    exact Set.mem_iUnion₂.mpr ⟨d, hd_t, hcd, x, y, hyV, hEq, hntr⟩
  let Bad : Set (Euc 2) :=
    ({(0 : Euc 2)} ∪ B_off) ∪
    (⋃ q ∈ Z, {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) η_pt ∧ ∃ x : SphereS2, G.extMap (x.1, c) = q}) ∪
    (⋃ a : α, {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) η₀ ∧
      ∃ (x : SphereS2) (y : Euc 2), y ∈ V a ∧
        G.extMap (x.1, c) = g a y ∧
        ¬ IsManifoldTransverseAt 4
          (fun u => G.extMap (sphereLocalParam4D x u, c)) (g a) (sphereLocalCoord4D x) y})
  have hBad_zero : MeasureTheory.volume Bad = 0 := by
    refine MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null
        (((Set.countable_singleton _).union hB_cnt).measure_zero MeasureTheory.volume)
        ((MeasureTheory.measure_biUnion_null_iff hZ_cnt).mpr fun q _ => hvol_pt q))
      (MeasureTheory.measure_iUnion_null hbad_a_zero)
  have hBall_pos : 0 < MeasureTheory.volume (Metric.ball (0 : Euc 2) η₀) :=
    Metric.measure_ball_pos MeasureTheory.volume 0 hη₀_pos
  have hne : (Metric.ball (0 : Euc 2) η₀ \ Bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hBall_pos.ne' (MeasureTheory.measure_mono_null hemp hBad_zero)
  obtain ⟨c, hc_ball, hc_nBad⟩ := hne
  have hc_lt_η₀ : ‖c‖ < η₀ := mem_ball_zero_iff.mp hc_ball
  have hc_le1 : ‖c‖ ≤ 1 := (hc_lt_η₀.trans_le hη₀_le1).le
  refine ⟨⟨c, mem_closedBall_zero_iff.mpr hc_le1⟩, ?_, hc_lt_η₀.trans_le (min_le_left _ _), ?_, ?_, ?_⟩
  · intro h0; exact hc_nBad (Or.inl (Or.inl (Or.inl h0)))
  · intro hB; exact hc_nBad (Or.inl (Or.inl (Or.inr hB)))
  · intro a x y hyV hEq
    by_contra hntr
    have hEq' : G.extMap (x.1, c) = g a y := by
      simpa [sphereLocalParam4D_sphereLocalCoord4D] using hEq
    exact hc_nBad (Or.inr (Set.mem_iUnion.mpr ⟨a, hc_ball, x, y, hyV, hEq', fun h => hntr (h hEq)⟩))
  · intro x hZ
    have hc_pt : c ∈ Metric.ball (0 : Euc 2) η_pt := Metric.ball_subset_ball (min_le_right _ _) hc_ball
    exact hc_nBad (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨G.parallelPushoff ⟨c, mem_closedBall_zero_iff.mpr hc_le1⟩ x,
      hZ, hc_pt, x, G.extMap_eq x ⟨c, mem_closedBall_zero_iff.mpr hc_le1⟩⟩)))

end CountableSardSphere

end Poincare4DModern.Core
