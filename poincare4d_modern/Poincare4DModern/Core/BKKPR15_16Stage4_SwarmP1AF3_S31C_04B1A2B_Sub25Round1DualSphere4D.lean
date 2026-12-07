import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1A2A_Sub25SheetThreshAndGraphPullback4D

/-!
# Frontier #3 `Sub2.5` `ChildB` — Module S31C_04B1A2B: Localized Round-1 Dual Sphere & Straightened Base Puncture
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1A2B_Sub25Round1DualSphere4D`)

Combines `S31C_04B1A1` (localized scale-1 push, single-step constant-inner thinning, 3D-vs-2D
base-slab clearance) and `S31C_04B1A2A` (sheet-pairing pre-threshold, shifted base-graph pullback)
to construct the complete localized Round-1 dual sphere package `S31CSub25RawDualSphere` feeding
`S31C_04B1B` (stereographic puncture + V2 dual sphere closure):

1. **Free-Radii Output Bundle (`S31CSub25RawDualSphere`)**:
   - Regular `S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')` with finite double
     points strictly inside the two open constant-offset contraction sheets
     `{swarmContractionCapParam s u | ‖u‖ < 1/2 - r₀}`;
   - Full 4D framing containment in `(Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing`
     and full 4D framing clearance from `Z_body`, foreign `(S1.T l).stage.toThickened.thickening`,
     own Stage-1 tori, all closed `.localFill` disks, `s2bLocalFillGropeUnion S1`, and all outer collars;
   - Global 2D core clearance from all Stage-3 attaching boundaries `b_A m ∪ b_B m` and all
     `swarmRound2ModelExactNeckAndSlab Qv m`, plus all hits with any `(sep.M_B1 m).disc.core`
     occurring strictly inside the two open sheets;
   - Normal-preserving straightened base chart `Φ_str := Φ_1.trans Φ₀` and smooth embedded puncture
     disc `γ_punc : ball 0 (1 + 5*ε_punc/2) → SphereS2` (`|γ_punc v 2| < 1/2`,
     `γ_punc 0 = swarmContractionHitPole`) with exact graph characterization
     `S_fin.core q = F_str (u, v) ↔ u = x_hit.1 ∧ q.1 = γ_punc v`.
2. **Smooth Neck-to-Sphere Inversion (`s31c_exists_smooth_neck_preimage`)** & closed obstacle lemmas.
3. **Headline Builder (`s31c_exists_sub25_rawDualSphere_one`)**.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Free-Radii Localized Dual-Sphere Output Structure (`S31CSub25RawDualSphere`) -/

section RawDualSphereStruct

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Free-radii localized Round-1 dual sphere with straightened base crossing and embedded puncture
disc `γ_punc`, feeding `S31C_04B1B` directly. -/
structure S31CSub25RawDualSphere
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ) where
  Th : S32CSub25SheetPairingThresh η_sixth Qv hLift S1 sep k
  S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')
  hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))
  hFinDP : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ S_fin.core p.1 = S_fin.core p.2}.Finite
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_lt : r₀ < 1 / 4
  hr₀_le : r₀ ≤ Th.r_hit
  o_s : Bool → ClosedD2
  ho_pos : ∀ s, 0 < ‖(o_s s : Euc 2)‖
  ho_lt : ∀ s, ‖(o_s s : Euc 2)‖ < Th.ε_sheet
  hDP_in_sheets : ∀ p₁ p₂ : SphereS2, p₁ ≠ p₂ → S_fin.core p₁ = S_fin.core p₂ →
    (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₁ = swarmContractionCapParam s u) ∧
    (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₂ = swarmContractionCapParam s u)
  hSheet_core_eq : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
    S_fin.core (swarmContractionCapParam s u) =
      (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (u.1, (o_s s).1))
  hSheet_hits_only : ∀ (m : Qv.Q.S.κ) (q : SphereS2) (v : ClosedD2),
    S_fin.core q = (sep.M_B1 m).disc.core v →
      ∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ q = swarmContractionCapParam s u
  hFraming_sub : Set.range S_fin.framing ⊆
    (Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing
  hFraming_disj_body : Disjoint (Set.range S_fin.framing) Z_body
  hFraming_disj_foreignStage1 : ∀ l : Qv.Q.S.κ, l ≠ k →
    Disjoint (Set.range S_fin.framing) (S1.T l).stage.toThickened.thickening
  hFraming_disj_ownTori : ∀ j : Fin (S1.C k).g,
    Disjoint (Set.range S_fin.framing) ((S1.t k).torusMap j '' modelPuncturedTorus4D)
  hFraming_disj_localFill : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (Set.range S_fin.framing)
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
  hFraming_disj_localFillGrope : Disjoint (Set.range S_fin.framing) (s2bLocalFillGropeUnion S1)
  hFraming_disj_collar : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hCore_clear_capBdy : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.core)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hCore_clear_neckSlab : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  x_hit : ClosedD2
  hx_inner : ‖(x_hit : Euc 2)‖ < 1 / 2
  hx_ret : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖(x_hit : Euc 2) - (S1.C k).u j‖
  Φ_str : SmoothEucDiffeo 4
  hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z
  r_str_box : ℝ
  hr_str_pos : 0 < r_str_box
  hΦ_fix_out : ∀ u v : Euc 2, u ∉ Metric.ball x_hit.1 r_str_box →
    Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)
  hBox_ret : ∀ u : Euc 2, u ∈ Metric.closedBall x_hit.1 r_str_box →
    ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u - (S1.C k).u j‖
  ε_punc : ℝ
  hε_pos : 0 < ε_punc
  hε_lt : ε_punc < 1 / 4
  U_ret : Set Euc4
  hUret_open : IsOpen U_ret
  hUret_sub : euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
    Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_ret
  hFstr_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret
  hFstr_bij : ∀ z ∈ U_ret, Function.Bijective (fderiv ℝ (chartAt Euc4 (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) z) ∘
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)) z)
  hFstr_inj : Set.InjOn ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret
  γ_punc : Euc 2 → Euc 3
  hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc))
  hγ_sphere : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → ‖γ_punc v‖ = 1
  hγ_0 : γ_punc 0 = swarmContractionHitPole.1
  hγ_neck : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → |(γ_punc v) 2| < 1 / 2
  hγ_inj : Set.InjOn γ_punc (Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc))
  hγ_imm : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → Function.Injective (fderiv ℝ γ_punc v)
  hγ_core_eq : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1 + 2 * ε_punc),
    S_fin.core ⟨γ_punc v, mem_sphere_zero_iff_norm.mpr (hγ_sphere v (by linarith [hε_pos]))⟩ =
      ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v))
  hγ_core_in_cball : ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_punc →
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) ∈
      (Qv.Q.cornerChart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 3
  hRet_graph_iff : ∀ (q : SphereS2) (u v : Euc 2),
    ‖u‖ ≤ 1 → (∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖) →
    ‖v‖ ≤ 1 + 2 * ε_punc →
    S_fin.core q = ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (u, v)) →
      u = x_hit.1 ∧ q.1 = γ_punc v

end RawDualSphereStruct

/-! ## Section 2: Smooth Neck-to-Sphere Preimage Inversion & Closed-Obstacle Helpers -/

section SmoothNeckPreimageAndClosedObs

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smooth inversion of a regular `CInfFramedSphere` along an injective regular `f : Euc 2 → M`
landing inside `S.core '' {y : SphereS2 | |y.1 2| < 1/2}`. -/
lemma s31c_exists_smooth_neck_preimage
    {K_obs : Set M} (S : CInfFramedSphere M K_obs)
    (hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S.framing (y, v)) ∘ sphereLocalFramedMap4D S y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (hNeck_inj : Set.InjOn S.core swarmContractionNeck)
    {U_w : Set (Euc 2)} (hUw_open : IsOpen U_w)
    {f : Euc 2 → M} (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_w)
    (hf_imm : ∀ w ∈ U_w, Function.Injective (fderiv ℝ (chartAt Euc4 (f w) ∘ f) w))
    (hf_inj : Set.InjOn f U_w)
    (hf_hit : ∀ w ∈ U_w, ∃ y : SphereS2, |y.1 2| < 1 / 2 ∧ S.core y = f w) :
    ∃ (q_0 : Euc 2 → Euc 3) (hnorm : ∀ w ∈ U_w, ‖q_0 w‖ = 1),
      ContDiffOn ℝ ∞ q_0 U_w ∧
      (∀ w ∈ U_w, |(q_0 w) 2| < 1 / 2) ∧
      Set.InjOn q_0 U_w ∧
      (∀ w ∈ U_w, Function.Injective (fderiv ℝ q_0 w)) ∧
      (∀ (w : Euc 2) (hw : w ∈ U_w),
        S.core ⟨q_0 w, mem_sphere_zero_iff_norm.mpr (hnorm w hw)⟩ = f w) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hNeck_cpt : IsCompact (swarmContractionNeck : Set SphereS2) :=
    (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs
      continuous_const).isCompact
  let q_s : Euc 2 → SphereS2 := fun w =>
    if hw : w ∈ U_w then Classical.choose (hf_hit w hw) else swarmContractionHitPole
  let q_0 : Euc 2 → Euc 3 := fun w => (q_s w).1
  have hnorm : ∀ w ∈ U_w, ‖q_0 w‖ = 1 := fun w _ => mem_sphere_zero_iff_norm.mp (q_s w).2
  have hneck : ∀ w ∈ U_w, |(q_0 w) 2| < 1 / 2 := fun w hw => by
    dsimp only [q_0, q_s]; rw [dite_eq_left hw]; exact (Classical.choose_spec (hf_hit w hw)).1
  have hcore : ∀ (w : Euc 2) (hw : w ∈ U_w),
      S.core ⟨q_0 w, mem_sphere_zero_iff_norm.mpr (hnorm w hw)⟩ = f w := fun w hw => by
    have hEq : (⟨q_0 w, mem_sphere_zero_iff_norm.mpr (hnorm w hw)⟩ : SphereS2) = q_s w := Subtype.ext rfl
    rw [hEq]; dsimp only [q_s]; rw [dite_eq_left hw]; exact (Classical.choose_spec (hf_hit w hw)).2
  have hinj : Set.InjOn q_0 U_w := fun w₁ hw₁ w₂ hw₂ hEq => by
    apply hf_inj hw₁ hw₂
    rw [← hcore w₁ hw₁, ← hcore w₂ hw₂]
    exact congrArg S.core (Subtype.ext hEq)
  -- Continuity of `q_s` at every `w₀ ∈ U_w` by compactness of `swarmContractionNeck`.
  have hqs_cont : ∀ w₀ ∈ U_w, ContinuousAt q_s w₀ := fun w₀ hw₀ => by
    rw [ContinuousAt, _root_.tendsto_nhds]
    intro V hV_open hq0_V
    let K_out : Set SphereS2 := swarmContractionNeck \ V
    have hKout_cpt : IsCompact K_out := hNeck_cpt.diff hV_open
    have hImg_cl : IsClosed (S.core '' K_out) := (hKout_cpt.image S.core.continuous).isClosed
    have hfw0_not : f w₀ ∉ S.core '' K_out := by
      rintro ⟨y, ⟨hy_neck, hy_notV⟩, hyEq⟩
      have hqs_eq : S.core (q_s w₀) = f w₀ := hcore w₀ hw₀
      have hqs_neck : q_s w₀ ∈ swarmContractionNeck := (hneck w₀ hw₀).le
      have hy_eq : y = q_s w₀ := hNeck_inj hy_neck hqs_neck (hyEq.trans hqs_eq.symm)
      exact hy_notV (hy_eq ▸ hq0_V)
    have hf_at : ContinuousAt f w₀ := hf_cd.continuousOn.continuousAt (hUw_open.mem_nhds hw₀)
    filter_upwards [hUw_open.mem_nhds hw₀, hf_at.preimage_mem_nhds (hImg_cl.isOpen_compl.mem_nhds hfw0_not)]
      with w hwU hw_not
    by_contra hnotV
    exact hw_not ⟨q_s w, ⟨(hneck w hwU).le, hnotV⟩, hcore w hwU⟩
  -- Smoothness and immersion property at every `w₀ ∈ U_w` via local inverse of `sphereLocalFramedMap4D S y₀`.
  have hAt : ∀ w₀ ∈ U_w, ContDiffAt ℝ ∞ q_0 w₀ ∧ Function.Injective (fderiv ℝ q_0 w₀) := fun w₀ hw₀ => by
    let y₀ : SphereS2 := q_s w₀
    let e := chartAt Euc4 (f w₀)
    have hfw0_eq : S.core y₀ = f w₀ := hcore w₀ hw₀
    have hsrc : f w₀ ∈ e.source := mem_chart_source Euc4 (f w₀)
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (f w₀) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f w₀)) hsrc
    have hef_cd : ContDiffAt ℝ ∞ (e ∘ f) w₀ :=
      contMDiffAt_iff_contDiffAt.mp (he_at.comp w₀ (hf_cd.contMDiffAt (hUw_open.mem_nhds hw₀)))
    let locF : Euc4 → M := sphereLocalFramedMap4D S y₀
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y₀, 0)
    have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D y₀) := by
      unfold sphereLocalParam4D
      split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    have hlocF_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ locF :=
      S.contMDiff_extMap.comp
        ((hparam_cd.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
          (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contMDiff
    have hlocF_z0 : locF z₀ = f w₀ := by
      change S.extMap (sphereLocalParam4D y₀ (euc4ToEuc2Prod z₀).1, (euc4ToEuc2Prod z₀).2) = f w₀
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [sphereLocalParam4D_sphereLocalCoord4D y₀]
      exact (S.extMap_eq y₀ ⟨0, mem_closedBall_self zero_le_one⟩).trans hfw0_eq
    have heloc_cd : ContDiffAt ℝ ∞ (e ∘ locF) z₀ :=
      contMDiffAt_iff_contDiffAt.mp ((hlocF_z0.symm ▸ he_at).comp z₀ (hlocF_sm z₀))
    have hbij : Function.Bijective (fderiv ℝ (e ∘ locF) z₀) := by
      have h := hReg y₀ ⟨0, mem_closedBall_self zero_le_one⟩
      have hfr : S.framing (y₀, ⟨0, mem_closedBall_self zero_le_one⟩) = f w₀ := hfw0_eq
      rwa [hfr] at h
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ locF) z₀).toLinearMap hbij).toContinuousLinearEquiv
    have hL : HasFDerivAt (e ∘ locF) (L : Euc4 →L[ℝ] Euc4) z₀ := by
      have hEq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ locF) z₀ := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (heloc_cd.differentiableAt (by simp)).hasFDerivAt
    let ph := heloc_cd.toOpenPartialHomeomorph (e ∘ locF) hL (by simp)
    have hz0_src : z₀ ∈ ph.source := heloc_cd.mem_toOpenPartialHomeomorph_source hL (by simp)
    have hph_coe : ∀ z, ph z = e (locF z) := fun z =>
      congrFun (heloc_cd.toOpenPartialHomeomorph_coe hL (by simp)) z
    have hph_symm_cd : ContDiffAt ℝ ∞ ph.symm (e (f w₀)) := by
      rw [← hlocF_z0]; exact heloc_cd.to_localInverse hL (by simp)
    -- Local continuous chart inverse `uChart : SphereS2 → Euc 2` matching `sphereLocalParam4D y₀` on a nhd of `y₀`.
    have hChart_ex : ∃ (uChart : SphereS2 → Euc 2) (V_y : Set SphereS2),
        IsOpen V_y ∧ y₀ ∈ V_y ∧ ContinuousAt uChart y₀ ∧ uChart y₀ = sphereLocalCoord4D y₀ ∧
        ∀ y ∈ V_y, sphereLocalParam4D y₀ (uChart y) = y.1 := by
      by_cases h0 : 0 ≤ y₀.1 2
      · let uPlus : SphereS2 → Euc 2 := fun y =>
          WithLp.toLp 2 ![y.1 0 / (1 + y.1 2), y.1 1 / (1 + y.1 2)]
        let V_y : Set SphereS2 := {y : SphereS2 | -(1 / 2 : ℝ) < y.1 2}
        have hVy_open : IsOpen V_y :=
          isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
        have hy0_V : y₀ ∈ V_y := by change -(1 / 2 : ℝ) < y₀.1 2; linarith
        have hcont : ContinuousAt uPlus y₀ := by
          have hd_ne : 1 + y₀.1 2 ≠ 0 := by linarith
          refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt).comp ?_
          rw [continuousAt_pi]; intro i; fin_cases i
          · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt).div
              (continuousAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt) hd_ne
          · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt).div
              (continuousAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt) hd_ne
        refine ⟨uPlus, V_y, hVy_open, hy0_V, hcont, by simp [uPlus, sphereLocalCoord4D, h0], fun y hy => ?_⟩
        simp only [sphereLocalParam4D, h0, ↓reduceIte]
        exact sphereS2HemispherePlus_uPlus (by change -(1 / 2 : ℝ) < y.1 2 at hy; linarith)
      · push Not at h0
        let uMinus : SphereS2 → Euc 2 := fun y =>
          WithLp.toLp 2 ![y.1 0 / (1 - y.1 2), -(y.1 1 / (1 - y.1 2))]
        let V_y : Set SphereS2 := {y : SphereS2 | y.1 2 < (1 / 2 : ℝ)}
        have hVy_open : IsOpen V_y :=
          isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
        have hy0_V : y₀ ∈ V_y := by change y₀.1 2 < 1 / 2; linarith
        have hcont : ContinuousAt uMinus y₀ := by
          have hd_ne : 1 - y₀.1 2 ≠ 0 := by linarith
          refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt).comp ?_
          rw [continuousAt_pi]; intro i; fin_cases i
          · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt).div
              (continuousAt_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt) hd_ne
          · exact ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt).div
              (continuousAt_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt) hd_ne).neg
        refine ⟨uMinus, V_y, hVy_open, hy0_V, hcont, by simp [uMinus, sphereLocalCoord4D, not_le.mpr h0], fun y hy => ?_⟩
        simp only [sphereLocalParam4D, not_le.mpr h0, ↓reduceIte]
        exact sphereS2HemisphereMinusOriented_uMinus (by change y.1 2 < 1 / 2 at hy; linarith)
    obtain ⟨uChart, V_y, hVy_open, hy0_V, huChart_cont, huChart_0, huChart_inv⟩ := hChart_ex
    have hcont_z : ContinuousAt (fun w : Euc 2 => euc2ProdToEuc4 (uChart (q_s w), 0)) w₀ :=
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.comp
        (huChart_cont.comp (hqs_cont w₀ hw₀))
    have hval_z0 : euc2ProdToEuc4 (uChart (q_s w₀), 0) = z₀ := by simp [z₀, y₀, huChart_0]
    have hq0_ev : q_0 =ᶠ[𝓝 w₀] fun w : Euc 2 => sphereLocalParam4D y₀ (euc4FstCLM (ph.symm (e (f w)))) := by
      filter_upwards [hUw_open.mem_nhds hw₀,
        (hqs_cont w₀ hw₀).preimage_mem_nhds (hVy_open.mem_nhds hy0_V),
        hcont_z.preimage_mem_nhds (ph.open_source.mem_nhds (hval_z0.symm ▸ hz0_src))] with w hwU hwV hwPh
      have hph_eq : ph (euc2ProdToEuc4 (uChart (q_s w), 0)) = e (f w) := by
        rw [hph_coe]
        change e (S.extMap (sphereLocalParam4D y₀ (euc4ToEuc2Prod (euc2ProdToEuc4 (uChart (q_s w), 0))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (uChart (q_s w), 0))).2)) = e (f w)
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
        rw [huChart_inv (q_s w) hwV, S.extMap_eq (q_s w) ⟨0, mem_closedBall_self zero_le_one⟩]
        exact congrArg e (hcore w hwU)
      have hinv := ph.left_inv hwPh
      rw [hph_eq] at hinv
      have hfst : uChart (q_s w) = euc4FstCLM (ph.symm (e (f w))) := by
        have := congrArg euc4FstCLM hinv
        simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this.symm
      rw [← hfst, huChart_inv (q_s w) hwV]
    have hq0_cd : ContDiffAt ℝ ∞ q_0 w₀ :=
      (hparam_cd.contDiffAt.comp _ (euc4FstCLM.contDiff.contDiffAt.comp _
        (hph_symm_cd.comp w₀ hef_cd))).congr_of_eventuallyEq hq0_ev
    have hq0_imm : Function.Injective (fderiv ℝ q_0 w₀) := by
      let G : Euc 3 → M := fun x => S.extMap (x, (0 : Euc 2))
      have hG_sm : ContMDiff (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc4)) ∞ G :=
        S.contMDiff_extMap.comp (contDiff_id.prodMk contDiff_const).contMDiff
      have hG_at : G (q_0 w₀) = f w₀ :=
        (S.extMap_eq y₀ ⟨0, mem_closedBall_self zero_le_one⟩).trans hfw0_eq
      have heG_cd : ContDiffAt ℝ ∞ (e ∘ G) (q_0 w₀) :=
        contMDiffAt_iff_contDiffAt.mp ((hG_at.symm ▸ he_at).comp _ (hG_sm (q_0 w₀)))
      have hev_comp : (e ∘ f) =ᶠ[𝓝 w₀] (e ∘ G) ∘ q_0 := by
        filter_upwards [hUw_open.mem_nhds hw₀] with w hwU
        change e (f w) = e (S.extMap ((q_s w).1, 0))
        rw [S.extMap_eq (q_s w) ⟨0, mem_closedBall_self zero_le_one⟩]
        exact (congrArg e (hcore w hwU)).symm
      have hfd_comp : fderiv ℝ (e ∘ f) w₀ = (fderiv ℝ (e ∘ G) (q_0 w₀)).comp (fderiv ℝ q_0 w₀) := by
        rw [hev_comp.fderiv_eq, fderiv_comp w₀ (heG_cd.differentiableAt (by simp)) (hq0_cd.differentiableAt (by simp))]
      have hcomp_inj : Function.Injective ((fderiv ℝ (e ∘ G) (q_0 w₀)) ∘ (fderiv ℝ q_0 w₀)) := by
        have h := hf_imm w₀ hw₀; rwa [hfd_comp] at h
      exact Function.Injective.of_comp hcomp_inj
    exact ⟨hq0_cd, hq0_imm⟩
  exact ⟨q_0, hnorm, fun w hw => (hAt w hw).1.contDiffWithinAt, hneck, hinj, fun w hw => (hAt w hw).2, hcore⟩

variable [SecondCountableTopology M] {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Closed union of all closed `.localFill` disks across all Stage-1 punctures `(l, j)`. -/
def s31cAllLocalFillClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  ⋃ x : {x : Σ l : Qv.Q.S.κ, Fin (S1.C l).g // ¬ S1.isParTorus x.1 x.2},
    (S1.B.base x.1.1).F (S1.ρ x.1.1) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C x.1.1).u x.1.2‖ ≤ (S1.δ x.1.1).1 x.1.2})

lemma s31cAllLocalFillClosed_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (s31cAllLocalFillClosed S1) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Piece (x : {x : Σ l : Qv.Q.S.κ, Fin (S1.C l).g // ¬ S1.isParTorus x.1 x.2}) : Set M :=
    (S1.B.base x.1.1).F (S1.ρ x.1.1) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C x.1.1).u x.1.2‖ ≤ (S1.δ x.1.1).1 x.1.2})
  have hPiece_sub (x : {x : Σ l : Qv.Q.S.κ, Fin (S1.C l).g // ¬ S1.isParTorus x.1 x.2}) :
      Piece x ⊆ Set.range (Qv.Q.S.whitney x.1.1).framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    let l := x.1.1
    have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
    let s := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖)
    have hs0 : 0 ≤ s := le_trans (S1.ρ l).2.1.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let p' : StandardHandle := (p.1, ⟨s • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hs0]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1])⟩)
    refine ⟨p', ?_⟩
    rw [← (Qv.Q.S.whitney l).extMap_eq p']
    change (Qv.Q.S.whitney l).extMap (handleToEuc4 p') =
      (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p))
    congr 1; exact (preparedThinMap_product_eq_v3 (S1.ρ l).1 (S1.B.a l) p.1.1 p.2.1).symm
  have hLF : LocallyFinite Piece := fun z => by
    obtain ⟨U, hUz, hUfin⟩ := Qv.Q.S.whitney_lf z
    let S_idx : Set {x : Σ l : Qv.Q.S.κ, Fin (S1.C l).g // ¬ S1.isParTorus x.1 x.2} :=
      {x | x.1.1 ∈ {l : Qv.Q.S.κ | (Set.range (Qv.Q.S.whitney l).framing ∩ U).Nonempty}}
    have hS_fin : S_idx.Finite := by
      refine (hUfin.biUnion fun l _ =>
        ((Set.finite_univ : (Set.univ : Set (Fin (S1.C l).g)).Finite).image fun j : Fin (S1.C l).g =>
          (⟨l, j⟩ : Σ k, Fin (S1.C k).g))).preimage Subtype.val_injective.injOn |>.subset ?_
      intro x hx
      exact Set.mem_biUnion hx ⟨x.1.2, trivial, rfl⟩
    refine ⟨U, hUz, hS_fin.subset ?_⟩
    rintro x ⟨y, hyP, hyU⟩
    exact ⟨y, hPiece_sub x hyP, hyU⟩
  refine hLF.isClosed_iUnion fun x => ?_
  let l := x.1.1
  have hF_cont : Continuous ((S1.B.base l).F (S1.ρ l)) :=
    (Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp
      ((contDiff_affDisc4DInv 0 2).comp
        ((contDiff_thinNormalMap4D
          (by linarith [(S1.B.a_room l).1, Qv.Q.bandStart_pos l] : 0 < 2 * S1.B.a l)
          (by linarith [(S1.B.a_room l).2] : 2 * S1.B.a l < 1)).comp
          (contDiff_affDisc4D 0 2))).continuous
  have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u x.1.2‖ ≤ (S1.δ l).1 x.1.2} :=
    isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
  exact ((hcl.isCompact.image (euc2ProdToEuc4CLM.continuous.comp
    (continuous_subtype_val.prodMap continuous_subtype_val))).image hF_cont).isClosed

lemma s31c_localFillGrope_sub_allLocalFillClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    s2bLocalFillGropeUnion S1 ⊆ s31cAllLocalFillClosed S1 := by
  rintro y hy
  rcases Set.mem_iUnion.mp hy with ⟨⟨l, j⟩, hyj⟩
  cases hk : S1.kind l j with
  | parallelTorus => simp only [hk] at hyj; exact False.elim hyj
  | localFill V fill _ _ _ _ _ _ =>
    simp only [hk] at hyj
    have hnot : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
    have hmem : y ∈ (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
      (Set.union_subset fill.hGA_sub fill.hGB_sub) hyj
    rcases hmem with ⟨z, ⟨p, ⟨hp1, _⟩, rfl⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨⟨l, j⟩, hnot⟩, handleToEuc4 p, ⟨p, hp1.le, rfl⟩, rfl⟩

lemma s31c_isClosed_allStage1Tori
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (⋃ l : Qv.Q.S.κ, ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D) := by
  have hLF : LocallyFinite (fun l : Qv.Q.S.κ =>
      ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D) :=
    (s2b_stage1_thickening_lf S1).subset fun l => by
      rw [S1.stage1_thickening_eq l]; exact Set.subset_union_right
  refine hLF.isClosed_iUnion fun l => isClosed_iUnion_of_finite fun j => ?_
  have hsub : modelPuncturedTorus4D ⊆ (S1.t l).torusOpenDom j := (S1.t l).htor_dom j
  exact (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    (((S1.t l).htor_cd j).continuousOn.mono hsub)).isClosed

end SmoothNeckPreimageAndClosedObs

/-! ## Section 3: Unconditional Localized Round-1 Dual Sphere Builder (`s31c_exists_sub25_rawDualSphere_one`) -/

section RawDualSphereBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1600000 in
/-- **Unconditional Localized Round-1 Dual Sphere Builder (`s31c_exists_sub25_rawDualSphere_one`)**:
Constructs `S31CSub25RawDualSphere` for any label `k : Qv.Q.S.κ` and any closed `Z_body`
avoiding `exactDualCore Qv m (sep.M_B1 m)` and `S1.B.swarmRetainedBase S1.ρ m`. -/
theorem s31c_exists_sub25_rawDualSphere_one
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (Z_body : Set M)
    (hZbody_cl : IsClosed Z_body)
    (hZbody_clear_exact : ∀ m : Qv.Q.S.κ, Disjoint Z_body (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (k : Qv.Q.S.κ) :
    Nonempty (S31CSub25RawDualSphere (η_sixth := s32cSixthCapRadius η_fill) Qv hLift S1 sep Z_body k) := by
  classical
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hCorner_pw := hFull.cornerChart_imgBall_pairwise_disjoint
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: Pre-threshold `Th` and self-double-point finiteness threshold `ε_self`.
  obtain ⟨Th⟩ := s31c_exists_sheet_pairing_thresh η_fill Qv hLift S1 sep k
  obtain ⟨ε_self, hεself_pos, _, hεself_spec⟩ :=
    SwarmV5.swarm_self_disc_parallelOffset_signs_close P.orient 1 zero_lt_one (sep.M_B1 k).disc
      (fun x y hxy hEq => by
        obtain ⟨h1, h2⟩ := sep.hMB1_dp_inner k x y hxy hEq
        exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩)
      (fun x y hxy hEq =>
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          ((discCoreMap4D_eq_core _ _).trans (hEq.trans (discCoreMap4D_eq_core _ _).symm))).mpr
          (sep.hM1_hit_transv k k true x y (by simp [hxy]) hEq))
      (sep.hMB1_finDP k)
  -- Step 2: Straightened unshifted base chart `(Φ₀, ε_slab)` + open injective regular domain `U_F0` + `ε_1`.
  obtain ⟨Φ₀, ε_max, hεmax0, hεmax_le, hΦ₀_snd, hΦ₀_out, hGraph_F0⟩ :=
    ownProbe.exists_straightened_baseChart S1 hS1_own k
  obtain ⟨ε_slab, hεslab0, hεslab_le, hSlab_disj_OS⟩ :=
    s31c_baseSlab_disj_outerSlab Qv hLift ownProbe S1 hS1_own k hεmax0 hεmax_le hΦ₀_snd hΦ₀_out hGraph_F0
  let x₀ := ownProbe.x₀ k
  let δ₀ := ownProbe.δ₀ k
  have hδ₀0 : 0 < δ₀ := ownProbe.hδ₀_pos k
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖}
  have hAret_cl : IsClosed A_ret :=
    (isClosed_le continuous_norm continuous_const).inter
      (by
        convert isClosed_iInter (fun j : Fin (S1.C k).g =>
          isClosed_le continuous_const (continuous_id.sub continuous_const).norm) using 1
        ext u; simp)
  have hAret_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  have hBox4_ret : ∀ u : Euc 2, u ∈ Metric.ball x₀.1 (4 * δ₀) →
      ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u - (S1.C k).u j‖ := fun u hu => by
    have hdu : ‖u - x₀.1‖ < 4 * δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    refine ⟨?_, fun j => ?_⟩
    · have htri : ‖u‖ ≤ ‖u - x₀.1‖ + ‖x₀.1‖ := by simpa [sub_add_cancel] using norm_add_le (u - x₀.1) x₀.1
      linarith [ownProbe.hx₀_band k, Qv.Q.bandStart_lt_half k]
    · have htri : ‖x₀.1 - (S1.C k).u j‖ ≤ ‖x₀.1 - u‖ + ‖u - (S1.C k).u j‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x₀.1 - u) (u - (S1.C k).u j)
      rw [norm_sub_rev] at htri
      linarith [ownProbe.hx₀_punc k j, ((S1.δ k).2 j).2]
  have hBox3_sub_A : Metric.closedBall x₀.1 (3 * δ₀) ⊆ A_ret := fun u hu => by
    have h := hBox4_ret u (Metric.closedBall_subset_ball (by linarith) hu)
    exact ⟨h.1.le, fun j => (h.2 j).le⟩
  have hΦ₀_pres_A : ∀ u v : Euc 2,
      euc4FstCLM (Φ₀.toEquiv (euc2ProdToEuc4 (u, v))) ∈ A_ret ↔ u ∈ A_ret := fun u v => by
    by_cases h3 : u ∈ Metric.ball x₀.1 (3 * δ₀)
    · have huA : u ∈ A_ret := hBox3_sub_A (Metric.ball_subset_closedBall h3)
      have hu'_ball : euc4FstCLM (Φ₀.toEquiv (euc2ProdToEuc4 (u, v))) ∈ Metric.ball x₀.1 (3 * δ₀) := by
        by_contra hout
        set u' := euc4FstCLM (Φ₀.toEquiv (euc2ProdToEuc4 (u, v)))
        have hEq : Φ₀.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u', v) := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ₀.toEquiv (euc2ProdToEuc4 (u, v)))]
          exact congrArg euc2ProdToEuc4 (Prod.ext rfl (by rw [hΦ₀_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]))
        have hfix := hΦ₀_out u' v fun h => hout h.1
        have hinj := Φ₀.toEquiv.injective (hEq.trans hfix.symm)
        have huu' : u = u' := by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM hinj
        exact hout (huu' ▸ h3)
      exact ⟨fun _ => huA, fun _ => hBox3_sub_A (Metric.ball_subset_closedBall hu'_ball)⟩
    · rw [hΦ₀_out u v fun h => h3 h.1]; simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  let F_base : Euc4 → M := (S1.B.base k).F (S1.ρ k)
  let F₀ : Euc4 → M := F_base ∘ Φ₀.toEquiv
  have hOK := (S1.B.base k).chartOK (S1.ρ k)
  let K_ret : Set Euc4 := handleToEuc4 '' {p : StandardHandle | ∀ j, (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖}
  have hKret_eq : K_ret = euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
    ext z; constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv1⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv1⟩), hup, rfl⟩
  have hKret_cpt : IsCompact K_ret := by
    rw [hKret_eq]; exact (hAret_cpt.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨U_base, hUbase_open, hKret_sub_Ub, hUb_sub_UF, hUbase_inj⟩ :=
    s31c_exists_open_inj_nhds_of_compact hOK.1 hKret_cpt hOK.2.2.2.1 hOK.2.1 hOK.2.2.1 hOK.2.2.2.2.1
  let U_F0 : Set Euc4 := Φ₀.toEquiv ⁻¹' U_base
  have hUF0_open : IsOpen U_F0 := hUbase_open.preimage Φ₀.contDiff_toFun.continuous
  have hF0_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ U_F0 :=
    (hOK.2.1.mono hUb_sub_UF).comp Φ₀.contDiff_toFun.contMDiff.contMDiffOn (fun _ hz => hz)
  have hF0_bij : ∀ z ∈ U_F0, Function.Bijective (fderiv ℝ (chartAt Euc4 (F₀ z) ∘ F₀) z) := fun z hz => by
    let e := chartAt Euc4 (F₀ z)
    have heF : ContDiffAt ℝ ∞ (e ∘ F_base) (Φ₀.toEquiv z) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _
          ((hOK.2.1.mono hUb_sub_UF).contMDiffAt (hUbase_open.mem_nhds hz)))
    have hcomp : fderiv ℝ (e ∘ F₀) z = (fderiv ℝ (e ∘ F_base) (Φ₀.toEquiv z)).comp (fderiv ℝ Φ₀.toEquiv z) :=
      fderiv_comp z (heF.differentiableAt (by simp)) (Φ₀.contDiff_toFun.differentiable (by simp) z)
    rw [hcomp]
    have hΦ_bij : Function.Bijective (fderiv ℝ Φ₀.toEquiv z) := by
      have h1 := fderiv_comp (Φ₀.toEquiv z) (Φ₀.contDiff_toFun.differentiable (by simp) z)
        (Φ₀.contDiff_invFun.differentiable (by simp) (Φ₀.toEquiv z))
      have h2 := fderiv_comp z (Φ₀.contDiff_invFun.differentiable (by simp) (Φ₀.toEquiv z))
        (Φ₀.contDiff_toFun.differentiable (by simp) z)
      have hleft : (fun w => Φ₀.toEquiv.symm (Φ₀.toEquiv w)) = id := funext Φ₀.toEquiv.left_inv
      have hright : (fun w => Φ₀.toEquiv (Φ₀.toEquiv.symm w)) = id := funext Φ₀.toEquiv.right_inv
      rw [hleft, fderiv_id] at h2
      rw [hright, fderiv_id] at h1
      exact ⟨fun a b hab => by
          have := congrArg (fderiv ℝ Φ₀.toEquiv.symm (Φ₀.toEquiv z)) hab
          simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h2).symm.trans
            (this.trans (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h2)),
        fun y => ⟨fderiv ℝ Φ₀.toEquiv.symm (Φ₀.toEquiv z) y, by
          simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) h1).symm⟩⟩
    exact (hOK.2.2.1 (Φ₀.toEquiv z) (hUb_sub_UF hz)).comp hΦ_bij
  have hF0_inj : Set.InjOn F₀ U_F0 := fun z₁ hz₁ z₂ hz₂ hEq =>
    Φ₀.toEquiv.injective (hUbase_inj hz₁ hz₂ hEq)
  have hKret_sub_UF0 : K_ret ⊆ U_F0 := by
    rw [hKret_eq]; rintro _ ⟨⟨u, v⟩, ⟨huA, hv1⟩, rfl⟩
    change Φ₀.toEquiv (euc2ProdToEuc4 (u, v)) ∈ U_base
    have hEq : Φ₀.toEquiv (euc2ProdToEuc4 (u, v)) =
        euc2ProdToEuc4 (euc4FstCLM (Φ₀.toEquiv (euc2ProdToEuc4 (u, v))), v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ₀.toEquiv (euc2ProdToEuc4 (u, v)))]
      exact congrArg euc2ProdToEuc4 (Prod.ext rfl (by rw [hΦ₀_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]))
    rw [hEq]; exact hKret_sub_Ub (hKret_eq ▸ ⟨(_, v), ⟨(hΦ₀_pres_A u v).mpr huA, hv1⟩, rfl⟩)
  have hF0_Kret_eq : F₀ '' K_ret = S1.B.swarmRetainedBase S1.ρ k := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hKret_eq] at hz; rcases hz with ⟨⟨u, v⟩, ⟨huA, hv1⟩, rfl⟩
      have hEq : Φ₀.toEquiv (euc2ProdToEuc4 (u, v)) =
          euc2ProdToEuc4 (euc4FstCLM (Φ₀.toEquiv (euc2ProdToEuc4 (u, v))), v) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ₀.toEquiv (euc2ProdToEuc4 (u, v)))]
        exact congrArg euc2ProdToEuc4 (Prod.ext rfl (by rw [hΦ₀_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]))
      exact ⟨Φ₀.toEquiv (euc2ProdToEuc4 (u, v)),
        hKret_eq ▸ (hEq.symm ▸ ⟨(_, v), ⟨(hΦ₀_pres_A u v).mpr huA, hv1⟩, rfl⟩), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [hKret_eq] at hz; rcases hz with ⟨⟨u, v⟩, ⟨huA, hv1⟩, rfl⟩
      let z' := Φ₀.toEquiv.symm (euc2ProdToEuc4 (u, v))
      have hz'_eq : Φ₀.toEquiv z' = euc2ProdToEuc4 (u, v) := Φ₀.toEquiv.apply_symm_apply _
      have hz'_v : euc4SndCLM z' = v := by
        have := hΦ₀_snd z'; rw [hz'_eq] at this; simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this.symm
      have hz'_split : z' = euc2ProdToEuc4 (euc4FstCLM z', v) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z']; exact congrArg euc2ProdToEuc4 (Prod.ext rfl hz'_v)
      have hz'_u : euc4FstCLM z' ∈ A_ret := (hΦ₀_pres_A (euc4FstCLM z') v).mp (by
        rw [← hz'_split, hz'_eq]; simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using huA)
      exact ⟨z', hKret_eq ▸ (hz'_split.symm ▸ ⟨(euc4FstCLM z', v), ⟨hz'_u, hv1⟩, rfl⟩), congrArg F_base hz'_eq⟩
  -- Shrink `ε_1 ∈ (0, ε_slab]` so `A_ret × closedBall 0 (1 + 2 * ε_1) ⊆ U_F0` AND avoids `(sep.M_B1 k).disc.core`!
  have hMBk_cl : IsClosed (Set.range (sep.M_B1 k).disc.core) :=
    (isCompact_range (sep.M_B1 k).disc.core.continuous).isClosed
  have hKret_open_ok : IsOpen (U_F0 ∩ F₀ ⁻¹' (Set.range (sep.M_B1 k).disc.core)ᶜ) :=
    hF0_cd.continuousOn.isOpen_inter_preimage hUF0_open hMBk_cl.isOpen_compl
  have hKret_sub_ok : K_ret ⊆ U_F0 ∩ F₀ ⁻¹' (Set.range (sep.M_B1 k).disc.core)ᶜ := fun z hz =>
    ⟨hKret_sub_UF0 hz, fun hmem =>
      Set.disjoint_left.mp (sep.hM1_clear_retBase k k) (hF0_Kret_eq ▸ ⟨z, hz, rfl⟩) (Or.inr hmem)⟩
  obtain ⟨r_th, hrth_pos, hrth_sub⟩ := hKret_cpt.exists_thickening_subset_open hKret_open_ok hKret_sub_ok
  let ε_1 : ℝ := min ε_slab (min (r_th / 4) (1 / 8))
  have hε1_pos : 0 < ε_1 := lt_min hεslab0 (lt_min (by positivity) (by norm_num))
  have hε1_le_slab : ε_1 ≤ ε_slab := min_le_left _ _
  have hε1_le_rth : ε_1 ≤ r_th / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε1_le18 : ε_1 ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hSlab_in_ok : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_1)) ⊆
      U_F0 ∩ F₀ ⁻¹' (Set.range (sep.M_B1 k).disc.core)ᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩
    by_cases hv1 : ‖v‖ ≤ 1
    · exact hKret_sub_ok (hKret_eq ▸ ⟨(u, v), ⟨huA, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩)
    · push Not at hv1
      have hvn : 0 < ‖v‖ := by linarith
      let v1 : Euc 2 := ‖v‖⁻¹ • v
      have hv1_n : ‖v1‖ = 1 := by
        dsimp only [v1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
      refine hrth_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, v1),
        hKret_eq ▸ ⟨(u, v1), ⟨huA, mem_closedBall_zero_iff.mpr hv1_n.le⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v1) = euc2ProdToEuc4 (0, v - v1) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hn : ‖euc2ProdToEuc4 (0, v - v1)‖ = ‖v - v1‖ := by
        have hsq : ‖euc2ProdToEuc4 (0, v - v1)‖ ^ 2 = ‖v - v1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v - v1)), norm_nonneg (v - v1)]
      have hvv1 : v - v1 = (‖v‖ - 1) • v1 := by
        dsimp only [v1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
      rw [hn, hvv1, norm_smul, Real.norm_of_nonneg (by linarith), hv1_n, mul_one]
      linarith [mem_closedBall_zero_iff.mp hv]
  have hSlab_sub_UF0 : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_1)) ⊆ U_F0 :=
    hSlab_in_ok.trans Set.inter_subset_left
  let K_base_slab : Set M := F₀ '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_1)))
  have hKbs_cpt : IsCompact K_base_slab :=
    ((hAret_cpt.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hF0_cd.continuousOn.mono hSlab_sub_UF0)
  have hKbs_disj_OS : Disjoint K_base_slab (C.scaledEmbed '' v0ModelOuterSlab) :=
    hSlab_disj_OS.mono_left <| Set.image_mono <| Set.image_mono <|
      Set.prod_mono (fun _ hu => mem_closedBall_zero_iff.mpr hu.1)
        (Metric.closedBall_subset_closedBall (by linarith))
  have hKbs_disj_MBk : Disjoint (Set.range (sep.M_B1 k).disc.core) K_base_slab := by
    rw [Set.disjoint_left]; rintro _ hMB ⟨z, hz, rfl⟩
    exact (hSlab_in_ok hz).2 hMB
  -- Step 3: Closed external obstacles `Z_ext`, `Z_ext_sheets`, `Z_ns`, `Z_MB_other`, `Z_MB_all`.
  have hNS_eq_img (m : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m =
        (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨z, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨z, (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hNS_sub_img (m : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
    rw [hNS_eq_img m]; rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 hz)), rfl⟩
  have hNS_cpt (m : Qv.Q.S.κ) : IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    have hModelNS_cpt : IsCompact v0ModelNeckAndSlab :=
      ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs
          continuous_const).isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
          (continuous_subtype_val.prodMk continuous_const))).union
        (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
          (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image
          swarmModelMeridianB.framing.continuous)
    rw [hNS_eq_img m]
    exact hModelNS_cpt.image_of_continuousOn
      (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono
        fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelNeckAndSlab_subset_ball2 hz)))
  let Z_col : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
  let Z_w_for : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.whitney l.1).core
  let Z_tor_all : Set M := ⋃ l : Qv.Q.S.κ, ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  let Z_forRet : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, S1.B.swarmRetainedBase S1.ρ l.1
  let Z_locFill : Set M := s31cAllLocalFillClosed S1
  let Z_ns_for : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1
  let Z_ext : Set M := (Z_col ∪ Z_w_for) ∪ (Z_tor_all ∪ Z_forRet) ∪ (Z_locFill ∪ Z_ns_for ∪ Z_body)
  have hZwfor_cl : IsClosed Z_w_for :=
    ((Qv.Q.S.whitney_lf.comp_injective Subtype.val_injective).subset fun l =>
      (Qv.Q.S.whitney l.1).range_core_subset).isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed
  have hZnsfor_cl : IsClosed Z_ns_for :=
    ((Qv.swarm_corner_balls_lf.comp_injective (Subtype.val_injective (p := fun m => m ≠ k))).subset
      fun m => hNS_sub_img m.1).isClosed_iUnion fun m => (hNS_cpt m.1).isClosed
  have hZext_cl : IsClosed Z_ext :=
    ((SwarmV5.swarm_twoRound_isClosed_allOuterCollars Qv).union hZwfor_cl).union
      ((s31c_isClosed_allStage1Tori S1).union (v0_isClosed_foreignRetBase S1 k)) |>.union
      (((s31cAllLocalFillClosed_isClosed S1).union hZnsfor_cl).union hZbody_cl)
  let Z_ext_sheets : Set M := Z_ext ∪ Set.range (Qv.Q.S.whitney k).core ∪ K_base_slab
  have hZextS_cl : IsClosed Z_ext_sheets :=
    (hZext_cl.union (isCompact_range (Qv.Q.S.whitney k).core.continuous).isClosed).union hKbs_cpt.isClosed
  let Z_ns : Set M := SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪ v0AllCapBdy Qv
  have hZns_cl : IsClosed Z_ns := (hNS_cpt k).isClosed.union (v0AllCapBdy_isClosed Qv)
  let Z_MB_other : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (sep.M_B1 m.1).disc.core
  have hZMBother_cl : IsClosed Z_MB_other :=
    (((s2b_sep_MB1_lf sep).comp_injective Subtype.val_injective).subset fun m =>
      (sep.M_B1 m.1).disc.range_core_subset).isClosed_iUnion fun m =>
      (isCompact_range (sep.M_B1 m.1).disc.core.continuous).isClosed
  let Z_MB_all : Set M := Z_MB_other ∪ Set.range (sep.M_B1 k).disc.core
  have hZMBall_cl : IsClosed Z_MB_all := hZMBother_cl.union hMBk_cl
  have hHalfSlab_eq : (sep.M_B1 k).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} =
      C.scaledEmbed '' v0ModelOuterSlab := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, (sep.validMB1.hCollar k p hp.1).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, sep.validMB1.hCollar k p hp.1⟩
  have hNS_disj_Zext : Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) Z_ext := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_))
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
    · refine disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun x hx hCol => ?_
      rcases hx with ⟨u, hu, rfl⟩ | hSlab
      · have h1 := v0ModelExactNeck_fst_snd hu
        have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
          have hr1b := swarmR1_bounds (u.1 2)
          unfold cliffRhoSq cliffR0; rw [h1.2.1, h1.2.2.1]
          have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
          have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
            nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
        have hcar : C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ∈ Qv.swarmClosedTorusCarrier k := by
          rcases cliffRhoSq_le_mem_stage_union_puncture hrho with hD | ⟨p, hp⟩
          · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hD, rfl⟩
          · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq k p, hp]
        exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear k l) hcar hCol
      · have hSlab' : x ∈ (sep.M_B1 k).disc.framing ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := hHalfSlab_eq.symm ▸ hSlab
        exact Set.disjoint_left.mp (SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv k (sep.M_B1 k)
          (sep.validMB1.hCollar k)) (Set.image_mono (fun _ hp => hp.1) hSlab') (Or.inl (Set.mem_iUnion.mpr ⟨l, hCol⟩))
    · refine disjoint_iUnion_right.mpr fun ⟨l, hlk⟩ => Set.disjoint_left.mpr fun x hx hW => ?_
      rcases hx with ⟨u, hu, rfl⟩ | hSlab
      · have h1 := v0ModelExactNeck_fst_snd hu
        have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
          have hr1b := swarmR1_bounds (u.1 2)
          unfold cliffRhoSq cliffR0; rw [h1.2.1, h1.2.2.1]
          have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
          have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
            nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
        have hcar : C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ∈ Qv.swarmClosedTorusCarrier k := by
          rcases cliffRhoSq_le_mem_stage_union_puncture hrho with hD | ⟨p, hp⟩
          · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hD, rfl⟩
          · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq k p, hp]
        exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear k l hlk.symm) hcar hW
      · have hSlab' : x ∈ (sep.M_B1 k).disc.framing ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := hHalfSlab_eq.symm ▸ hSlab
        exact Set.disjoint_left.mp (SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv k (sep.M_B1 k)
          (sep.validMB1.hCollar k)) (Set.image_mono (fun _ hp => hp.1) hSlab') (Or.inr (Set.mem_iUnion.mpr ⟨l, hW⟩))
    · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
        ((sep.hM1_clear_stage1Tor k l j).mono_right (Set.subset_union_right.trans'
          (extra05_neckSlab_sub_exactDualCore Qv k (sep.M_B1 k) (sep.validMB1.hCollar k)))).symm
    · exact disjoint_iUnion_right.mpr fun ⟨l, hlk⟩ => (hRetNS k l hlk.symm).symm
    · exact disjoint_iUnion_right.mpr fun ⟨⟨l, j⟩, hnot⟩ =>
        ((sep.hM1_clear_localFill_closed k l j hnot).mono_right (Set.subset_union_right.trans'
          (extra05_neckSlab_sub_exactDualCore Qv k (sep.M_B1 k) (sep.validMB1.hCollar k)))).symm
    · exact disjoint_iUnion_right.mpr fun ⟨m, hmk⟩ => (hCorner_pw hmk.symm).mono (hNS_sub_img k) (hNS_sub_img m)
    · exact ((hZbody_clear_exact k).mono_right
        (extra05_neckSlab_sub_exactDualCore Qv k (sep.M_B1 k) (sep.validMB1.hCollar k))).symm
  have hMBk_core_disj_Zext : Disjoint (Set.range (sep.M_B1 k).disc.core) Z_ext := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_))
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
    · exact disjoint_iUnion_right.mpr (sep.validMB1.hOuterCollarCore k)
    · exact disjoint_iUnion_right.mpr fun l => sep.validMB1.hWhitneyCore k l.1
    · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
        ((sep.hM1_clear_stage1Tor k l j).mono_right (Set.subset_union_right.trans' Set.subset_union_right)).symm
    · exact disjoint_iUnion_right.mpr fun l => ((sep.hM1_clear_retBase k l.1).mono_right Set.subset_union_right).symm
    · exact disjoint_iUnion_right.mpr fun ⟨⟨l, j⟩, hnot⟩ =>
        ((sep.hM1_clear_localFill_closed k l j hnot).mono_right (Set.subset_union_right.trans' Set.subset_union_right)).symm
    · refine disjoint_iUnion_right.mpr fun ⟨m, hmk⟩ => Set.disjoint_left.mpr fun x ⟨u, hu⟩ hm => ?_
      by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab k m) ⟨u, hu_half, hu⟩ hm
      · have hslab : x ∈ C.scaledEmbed '' v0ModelOuterSlab :=
          hHalfSlab_eq ▸ ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨not_lt.mp hu_half, rfl⟩, hu⟩
        exact Set.disjoint_left.mp (hCorner_pw hmk.symm)
          (hNS_sub_img k (hNS_eq_img k ▸ Set.image_mono Set.subset_union_right hslab)) (hNS_sub_img m hm)
    · exact ((hZbody_clear_exact k).mono_right Set.subset_union_right).symm
  have hOuter_disj_ZextS : Disjoint ((sep.M_B1 k).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_ext_sheets := by
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) (hHalfSlab_eq.symm ▸ hKbs_disj_OS.symm)
    · rw [hHalfSlab_eq]
      exact hNS_disj_Zext.mono_left (hNS_eq_img k ▸ Set.image_mono Set.subset_union_right)
    · exact ((SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv k (sep.M_B1 k)
        (sep.validMB1.hCollar k)).mono_left (Set.image_mono fun _ hp => hp.1)).mono_right
        fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨k, hy⟩)
  have hCore_disj_ZextS : Disjoint (Set.range (sep.M_B1 k).disc.core) Z_ext_sheets :=
    Disjoint.union_right (Disjoint.union_right hMBk_core_disj_Zext (sep.validMB1.hWhitneyCore k k)) hKbs_disj_MBk
  have hOuter_disj_ZMBother : Disjoint ((sep.M_B1 k).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_MB_other := by
    rw [hHalfSlab_eq]
    refine disjoint_iUnion_right.mpr fun ⟨m, hmk⟩ => Set.disjoint_left.mpr fun x hx ⟨v, hv⟩ => ?_
    by_cases hv_half : ‖(v : Euc 2)‖ < 1 / 2
    · exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab m k) ⟨v, hv_half, hv⟩
        (hNS_eq_img k ▸ Set.image_mono Set.subset_union_right hx)
    · have hm_img : x ∈ (Qv.Q.cornerChart m).chart.imgBall := by
        rw [← hv]
        change (sep.M_B1 m).disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ _
        rw [sep.validMB1.hCollar m (v, ⟨0, mem_closedBall_self zero_le_one⟩) (not_lt.mp hv_half)]
        exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩)), rfl⟩
      exact Set.disjoint_left.mp (hCorner_pw hmk.symm)
        (hNS_sub_img k (hNS_eq_img k ▸ Set.image_mono Set.subset_union_right hx)) hm_img
  have hOuter_disj_ownInner : Disjoint ((sep.M_B1 k).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
      ((sep.M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) := by
    rw [hHalfSlab_eq]
    exact (sep.validMB1.hInner_clear_neckSlab k k).symm.mono_left
      (hNS_eq_img k ▸ Set.image_mono Set.subset_union_right)
  have hInner_disj_Zns : Disjoint ((sep.M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z_ns :=
    Disjoint.union_right (sep.validMB1.hInner_clear_neckSlab k k)
      (disjoint_iUnion_right.mpr (sep.hMB1_inner_clear_capBdy k))
  -- Step 4: Single-step constant-inner thinning of `sep.M_B1 k` via `s31c_exists_capB_constInner_thin`!
  obtain ⟨r_inj, r_1, r₀, ρ, hρ0, hρ1, ha0, ha1,
      hrinj0, hrinj_lt, hr10, hr1_le, hr₀0, hr₀_lt_r1, hr₀_le_cap, hρ_le_cap,
      hMBk_inj_outer, _,
      hThin_collar, hThin_sub, hThin_const, hThin_snd, hThin_extS, hThin_ns_in,
      hThin_MBother, hThin_ownr1, hThin_sep⟩ :=
    s31c_exists_capB_constInner_thin C hR4 (sep.M_B1 k) (sep.validMB1.hCollar k)
      hZextS_cl hZns_cl hZMBother_cl
      hOuter_disj_ZextS hOuter_disj_ZMBother hOuter_disj_ownInner hCore_disj_ZextS hInner_disj_Zns
      Th.hr_pos (lt_min Th.hε_pos hεself_pos)
  let M_B_thin := (sep.M_B1 k).thinHalfCollar_v5 hρ0 hρ1 ha0 ha1
  have hr₀_lt14 : r₀ < 1 / 4 := by linarith
  have hρhalf_pos : 0 < ρ / 2 := half_pos hρ0
  have hρhalf_le1 : ρ / 2 ≤ 1 := by linarith
  let o_s (s : Bool) : ClosedD2 := s31cSheetOffD s hρhalf_pos.le hρhalf_le1
  have ho_norm (s : Bool) : ‖(o_s s : Euc 2)‖ = ρ / 2 := s31cSheetOff_norm s hρhalf_pos.le
  have ho_lt_Th (s : Bool) : ‖(o_s s : Euc 2)‖ < Th.ε_sheet := by
    rw [ho_norm]; have h1 : ρ ≤ Th.ε_sheet := (hρ_le_cap.trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have ho_lt_self (s : Bool) : ‖(o_s s : Euc 2)‖ < ε_self := by
    rw [ho_norm]; have h1 : ρ ≤ ε_self := (hρ_le_cap.trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  -- Step 5: Exact-neck contraction sphere `D_m` + double-point localization & finiteness + outer `Z_MB_all` clearance!
  have hChart_small : ∀ t : HalfLine,
      stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
        chainControlRadius (extra05_r2WhitRadius η_fill) 3 (by omega) t := fun t =>
    (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
      ((extra05_twoRoundEta_le_chain3_r1PreSlab η_fill t).trans
        ((chainControlRadius_le_self _ (by omega) t).trans
          ((extra05_r1PreSlab_le_r1SlabClear η_fill t).trans
            ((extra05_r1SlabClear_le_r1Whit η_fill t).trans
              (extra05_r1Whit_le_r1Cap η_fill t)))))
  obtain ⟨D_m, hDm_neck, hDm_cap, hDm_core_eq⟩ :=
    SwarmV5.exists_swarmRound2_exact_contraction_of_capB Qv hLift k M_B_thin hThin_collar
      (fun s l => (hThin_extS s).mono_right fun _ hy => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩))))))
      (fun s l => (hThin_extS s).mono_right fun _ hy => by
        by_cases hlk : l = k
        · subst l; exact Or.inl (Or.inr hy)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, hy⟩))))))
      ((sep.validMB1.hSmall k).mono hThin_sub) hChart_small
  -- Partition `SphereS2` into open neck `{|q 2| < 1/2}` vs caps `{swarmContractionCapParam s u}`!
  have hSphere_cases : ∀ q : SphereS2,
      |q.1 2| < 1 / 2 ∨ ∃ (s : Bool) (u : ClosedD2), q = swarmContractionCapParam s u := fun q => by
    by_cases h : |q.1 2| < 1 / 2
    · exact Or.inl h
    · right
      have hge : 1 / 2 ≤ |q.1 2| := not_lt.mp h
      by_cases hle : |q.1 2| ≤ 1 / 2
      · -- Boundary latitude `|q 2| = 1/2`: belongs to `swarmContractionCapParam` with `‖u‖ = 1`!
        have habs : |q.1 2| = 1 / 2 := le_antisymm hle hge
        have hxy_sq : q.1 0 ^ 2 + q.1 1 ^ 2 = 3 / 4 := by
          have h1 : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := by
            have hn := mem_sphere_zero_iff_norm.mp q.2
            have hsq : ‖q.1‖ ^ 2 = 1 := by rw [hn, one_pow]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
            simpa [Real.norm_eq_abs, sq_abs] using hsq
          have h2 : q.1 2 ^ 2 = 1 / 4 := by rw [← sq_abs, habs]; norm_num
          linarith
        have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        let u0 : Euc 2 := WithLp.toLp 2 ![-(2 / Real.sqrt 3) * q.1 0, -(2 / Real.sqrt 3) * q.1 1]
        have hu0_sq : ‖u0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [u0, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hdiv : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, h3sq]; norm_num
          calc (-(2 / Real.sqrt 3) * q.1 0) ^ 2 + (-(2 / Real.sqrt 3) * q.1 1) ^ 2
              = (2 / Real.sqrt 3) ^ 2 * (q.1 0 ^ 2 + q.1 1 ^ 2) := by ring
            _ = (4 / 3) * (3 / 4) := by rw [hdiv, hxy_sq]
            _ = 1 := by norm_num
        have hu0_n : ‖u0‖ = 1 := by nlinarith [norm_nonneg u0]
        let uD : ClosedD2 := ⟨u0, mem_closedBall_zero_iff.mpr hu0_n.le⟩
        have hsqrt : Real.sqrt (1 - (3 / 4 : ℝ) * ‖(uD : Euc 2)‖ ^ 2) = 1 / 2 := by
          change Real.sqrt (1 - (3 / 4 : ℝ) * ‖u0‖ ^ 2) = 1 / 2
          rw [hu0_sq]; norm_num; rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        refine ⟨decide (0 ≤ q.1 2), uD, Subtype.ext (by
          ext i; fin_cases i
          · change q.1 0 = -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * q.1 0); field_simp [h3pos.ne']
          · change q.1 1 = -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * q.1 1); field_simp [h3pos.ne']
          · change q.1 2 = if decide (0 ≤ q.1 2) then Real.sqrt (1 - (3 / 4 : ℝ) * ‖(uD : Euc 2)‖ ^ 2)
              else -Real.sqrt (1 - (3 / 4 : ℝ) * ‖(uD : Euc 2)‖ ^ 2)
            rw [hsqrt]
            by_cases hpos : 0 ≤ q.1 2
            · simp [hpos]; rwa [abs_of_nonneg hpos] at habs
            · simp [hpos]; push Not at hpos; rw [abs_of_neg hpos] at habs; linarith)⟩
      · have hcov := congrArg (fun S => q ∈ S) swarmContraction_param_cover
        simp only [mem_union, mem_univ, iff_true] at hcov
        rcases hcov with (hneck | ⟨u, hu⟩) | ⟨u, hu⟩
        · exact (hle hneck).elim
        · exact ⟨true, u, hu.symm⟩
        · exact ⟨false, u, hu.symm⟩
  -- Explicit formula for `M_B_thin.disc.framing (u, swarmContractionOffset s)` inside `(sep.M_B1 k).disc.framing`.
  have hThin_to_MBk (s : Bool) (u : ClosedD2) :
      ∃ w : ClosedD2, M_B_thin.disc.framing (u, swarmContractionOffset s) = (sep.M_B1 k).disc.framing (u, w) ∧
        (if s then 0 < (w : Euc 2) 0 else (w : Euc 2) 0 < 0) := by
    let sc : ℝ := thinNormalScale ρ (2 * (1 / 2 - r₀ / 2)) (2 * ‖(u : Euc 2)‖)
    have hsc_pos : 0 < sc := lt_of_lt_of_le hρ0 (thinNormalScale_bounds hρ1 _).1
    have hsc_le1 : sc ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let w : ClosedD2 := ⟨sc • (swarmContractionOffset s : Euc 2), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hsc_pos.le]
      have h1 : ‖(swarmContractionOffset s : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp (swarmContractionOffset s).2
      nlinarith)⟩
    refine ⟨w, ?_, ?_⟩
    · change (sep.M_B1 k).disc.extMap (preparedThinMap ρ (1 / 2 - r₀ / 2)
        (handleToEuc4 (u, swarmContractionOffset s))) = (sep.M_B1 k).disc.framing (u, w)
      rw [handleToEuc4, preparedThinMap_product_eq_v3, ← (sep.M_B1 k).disc.extMap_eq (u, w)]; rfl
    · cases s <;> simp [w, swarmContractionOffset] <;> linarith
  -- Prove EVERY double point of `D_m.sphere.core` lies strictly in `O_in × O_in`!
  have hDm_dp_in_sheets : ∀ p₁ p₂ : SphereS2, p₁ ≠ p₂ → D_m.sphere.core p₁ = D_m.sphere.core p₂ →
      (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₁ = swarmContractionCapParam s u) ∧
      (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₂ = swarmContractionCapParam s u) := by
    have hOneSide : ∀ q₁ q₂ : SphereS2, q₁ ≠ q₂ → D_m.sphere.core q₁ = D_m.sphere.core q₂ →
        ∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ q₁ = swarmContractionCapParam s u := by
      intro q₁ q₂ hne hEq
      have hNeck_vs_Cap : ∀ (qn : SphereS2) (s : Bool) (u : ClosedD2),
          |qn.1 2| < 1 / 2 → D_m.sphere.core qn ≠ M_B_thin.disc.framing (u, swarmContractionOffset s) := by
        intro qn s u hqn hHit
        rw [hDm_neck qn hqn.le] at hHit
        by_cases hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
        · rw [hThin_collar (u, swarmContractionOffset s) hu_half] at hHit
          have hz4_1 : swarmBlendNeckShifted (1 / 16) (qn.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (v0ModelExactNeck_fst_snd hqn.le).2.2.2.2.2)
          have hz4_2 : swarmModelMeridianB.framing (u, swarmContractionOffset s) ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩))
          have hzeq := C.scaledEmbed_injOn hR4.le hz4_1 hz4_2 hHit
          have hs1 := s31c_modelExactNeck_open_snd_gt hqn
          have hs2 := v0ModelMeridianB_w1Zero_snd_norm (u, swarmContractionOffset s)
            (by cases s <;> simp [swarmContractionOffset])
          rw [hzeq, hs2] at hs1; linarith [mem_closedBall_zero_iff.mp u.2]
        · push Not at hu_half
          by_cases hu_mid : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
          · obtain ⟨⟨z0, hz0_b2, hz0_eq⟩, hz0_snd⟩ := hThin_snd s u hu_mid hu_half
            have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz0_b2)
            rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz0_snd
            rw [← hz0_eq] at hHit
            have hz4_1 : swarmBlendNeckShifted (1 / 16) (qn.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (v0ModelExactNeck_fst_snd hqn.le).2.2.2.2.2)
            have hzeq := C.scaledEmbed_injOn hR4.le hz4_1 hz0_4 hHit
            have hs1 := s31c_modelExactNeck_open_snd_gt hqn
            rw [hzeq] at hs1; linarith
          · push Not at hu_mid
            exact hThin_ns_in s u hu_mid.le (Or.inl (hHit ▸ ⟨qn, hqn.le, rfl⟩))
      rcases hSphere_cases q₁ with hq1_neck | ⟨s₁, u₁, rfl⟩
      · exfalso
        rcases hSphere_cases q₂ with hq2_neck | ⟨s₂, u₂, rfl⟩
        · rw [hDm_neck q₁ hq1_neck.le, hDm_neck q₂ hq2_neck.le] at hEq
          have hz4 (q : SphereS2) (hq : |q.1 2| ≤ 1 / 2) :
              swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (v0ModelExactNeck_fst_snd hq).2.2.2.2.2)
          exact hne (s31c_modelExactNeck_injOn hq1_neck.le hq2_neck.le
            (C.scaledEmbed_injOn hR4.le (hz4 q₁ hq1_neck.le) (hz4 q₂ hq2_neck.le) hEq))
        · rw [hDm_cap s₂ u₂] at hEq; exact hNeck_vs_Cap q₁ s₂ u₂ hq1_neck hEq
      · by_cases hu1_in : ‖(u₁ : Euc 2)‖ < 1 / 2 - r₀
        · exact ⟨s₁, u₁, hu1_in, rfl⟩
        · exfalso; push Not at hu1_in
          rcases hSphere_cases q₂ with hq2_neck | ⟨s₂, u₂, rfl⟩
          · rw [hDm_cap s₁ u₁] at hEq; exact hNeck_vs_Cap q₂ s₁ u₁ hq2_neck hEq.symm
          · rw [hDm_cap s₁ u₁, hDm_cap s₂ u₂] at hEq
            by_cases hu2_r1 : ‖(u₂ : Euc 2)‖ ≤ 1 / 2 - r_1
            · exact hThin_sep s₁ s₂ u₁ u₂ hu1_in hu2_r1 hEq
            · push Not at hu2_r1
              obtain ⟨w₁, hw1_eq, hw1_sgn⟩ := hThin_to_MBk s₁ u₁
              obtain ⟨w₂, hw2_eq, hw2_sgn⟩ := hThin_to_MBk s₂ u₂
              rw [hw1_eq, hw2_eq] at hEq
              have hpeq := hMBk_inj_outer (show 1 / 2 - r_inj ≤ ‖(u₁ : Euc 2)‖ by linarith)
                (show 1 / 2 - r_inj ≤ ‖(u₂ : Euc 2)‖ by linarith) hEq
              have huEq : u₁ = u₂ := congrArg Prod.fst hpeq
              have hwEq : w₁ = w₂ := congrArg Prod.snd hpeq
              have hsEq : s₁ = s₂ := by
                cases s₁ <;> cases s₂ <;> simp at hw1_sgn hw2_sgn ⊢
                · rw [hwEq] at hw1_sgn; linarith
                · rw [hwEq] at hw1_sgn; linarith
              subst hsEq; subst huEq; exact hne rfl
    exact fun p₁ p₂ hne hEq => ⟨hOneSide p₁ p₂ hne hEq, hOneSide p₂ p₁ hne.symm hEq.symm⟩
  -- Finiteness of `D_m.sphere.core` double points via `ε_self`!
  have hDm_dp_fin : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ D_m.sphere.core p.1 = D_m.sphere.core p.2}.Finite := by
    let mapP (s₁ s₂ : Bool) (uv : ClosedD2 × ClosedD2) : SphereS2 × SphereS2 :=
      (swarmContractionCapParam s₁ uv.1, swarmContractionCapParam s₂ uv.2)
    have hPairFin (s₁ s₂ : Bool) :
        {uv : ClosedD2 × ClosedD2 | (uv.1 ≠ uv.2 ∨ (o_s s₁).1 ≠ (o_s s₂).1) ∧
          discOffsetCore4D (sep.M_B1 k).disc (o_s s₁).1 uv.1.1 =
          discOffsetCore4D (sep.M_B1 k).disc (o_s s₂).1 uv.2.1}.Finite := by
      obtain ⟨e, _, _⟩ := hεself_spec (o_s s₁).1 (o_s s₂).1 (ho_lt_self s₁) (ho_lt_self s₂)
      have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (sep.M_B1 k).disc.core p.1 = (sep.M_B1 k).disc.core p.2} :=
        (sep.hMB1_finDP k).to_subtype
      have : Finite {uv : ClosedD2 × ClosedD2 | (uv.1 ≠ uv.2 ∨ (o_s s₁).1 ≠ (o_s s₂).1) ∧
          discOffsetCore4D (sep.M_B1 k).disc (o_s s₁).1 uv.1.1 =
          discOffsetCore4D (sep.M_B1 k).disc (o_s s₂).1 uv.2.1} := Finite.of_equiv _ e
      exact Set.toFinite _
    refine (Set.finite_iUnion fun s₁ : Bool => Set.finite_iUnion fun s₂ : Bool =>
      (hPairFin s₁ s₂).image (mapP s₁ s₂)).subset ?_
    rintro ⟨p₁, p₂⟩ ⟨hne, hEq⟩
    obtain ⟨⟨s₁, u₁, hu1, rfl⟩, ⟨s₂, u₂, hu2, rfl⟩⟩ := hDm_dp_in_sheets p₁ p₂ hne hEq
    refine Set.mem_iUnion.mpr ⟨s₁, Set.mem_iUnion.mpr ⟨s₂, ⟨(u₁, u₂), ⟨?_, ?_⟩, rfl⟩⟩⟩
    · by_cases hs : s₁ = s₂
      · subst hs; left; intro huEq; subst huEq; exact hne rfl
      · right; intro hoEq
        have h0 := congrArg (fun v : Euc 2 => v 0) hoEq
        cases s₁ <;> cases s₂ <;> simp [o_s, s31cSheetOffD, s31cSheetOff] at hs h0 <;> linarith
    · rw [hDm_cap s₁ u₁, hDm_cap s₂ u₂, hThin_const s₁ u₁ hu1.le, hThin_const s₂ u₂ hu2.le] at hEq
      exact hEq
  -- Compact outer part `K_outer_sph := D_m.sphere.core '' O_inᶜ` avoids `Z_MB_all`!
  let O_in : Set SphereS2 :=
    ⋃ s : Bool, (swarmContractionCapParam s) '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2 - r₀}
  have hOin_open : IsOpen O_in := by
    have hEq : O_in = {q : SphereS2 | Real.sqrt (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2) < |q.1 2|} := by
      ext q; constructor
      · rintro hmem
        rcases Set.mem_iUnion.mp hmem with ⟨s, u, hu, rfl⟩
        change Real.sqrt (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2) < |(swarmContractionCapParam s u).1 2|
        have hval : |(swarmContractionCapParam s u).1 2| = Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) := by
          cases s <;> simp [swarmContractionCapParam, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [hval]
        refine Real.sqrt_lt_sqrt (by nlinarith) ?_
        have hsq : ‖(u : Euc 2)‖ ^ 2 < (1 / 2 - r₀) ^ 2 := by nlinarith [norm_nonneg (u : Euc 2)]
        linarith
      · intro hgt
        have hgt12 : 1 / 2 < |q.1 2| := by
          have h1 : 1 / 2 < Real.sqrt (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
          linarith
        rcases hSphere_cases q with hneck | ⟨s, u, rfl⟩
        · linarith
        · refine Set.mem_iUnion.mpr ⟨s, u, ?_, rfl⟩
          have hval : |(swarmContractionCapParam s u).1 2| = Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) := by
            cases s <;> simp [swarmContractionCapParam, abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [hval] at hgt
          have hsq := Real.lt_of_sqrt_lt_sqrt hgt
          change ‖(u : Euc 2)‖ < 1 / 2 - r₀
          nlinarith [norm_nonneg (u : Euc 2)]
    rw [hEq]
    exact isOpen_lt continuous_const (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs)
  let K_outer_sph : Set M := D_m.sphere.core '' O_inᶜ
  have hKout_cpt : IsCompact K_outer_sph := hOin_open.isClosed_compl.isCompact.image D_m.sphere.core.continuous
  have hKout_disj_MBall : Disjoint K_outer_sph Z_MB_all := by
    rw [Set.disjoint_left]; rintro _ ⟨q, hqOut, rfl⟩ (hOther | ⟨v, hvEq⟩)
    · rcases hSphere_cases q with hneck | ⟨s, u, rfl⟩
      · rw [hDm_neck q hneck.le] at hOther
        rcases Set.mem_iUnion.mp hOther with ⟨⟨m, hmk⟩, v, hvEq⟩
        by_cases hv_half : ‖(v : Euc 2)‖ < 1 / 2
        · exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab m k) ⟨v, hv_half, hvEq⟩
            (Or.inl ⟨q, hneck.le, rfl⟩)
        · have hm_img : (sep.M_B1 m).disc.core v ∈ (Qv.Q.cornerChart m).chart.imgBall := by
            change (sep.M_B1 m).disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ _
            rw [sep.validMB1.hCollar m (v, ⟨0, mem_closedBall_self zero_le_one⟩) (not_lt.mp hv_half)]
            exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
              ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩)), rfl⟩
          exact Set.disjoint_left.mp (hCorner_pw hmk.symm) (hNS_sub_img k (Or.inl ⟨q, hneck.le, rfl⟩)) (hvEq ▸ hm_img)
      · have hu_ge : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ := by
          by_contra hlt; push Not at hlt; exact hqOut (Set.mem_iUnion.mpr ⟨s, u, hlt, rfl⟩)
        rw [hDm_cap s u] at hOther
        exact hThin_MBother s u hu_ge hOther
    · rcases hSphere_cases q with hneck | ⟨s, u, rfl⟩
      · rw [hDm_neck q hneck.le] at hvEq
        by_cases hv_half : ‖(v : Euc 2)‖ < 1 / 2
        · exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab k k) ⟨v, hv_half, hvEq⟩
            (Or.inl ⟨q, hneck.le, rfl⟩)
        · have hv_eq : (sep.M_B1 k).disc.core v = C.scaledEmbed (swarmModelMeridianB.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
            sep.validMB1.hCollar k (v, ⟨0, mem_closedBall_self zero_le_one⟩) (not_lt.mp hv_half)
          rw [hv_eq] at hvEq
          have hz4_1 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (v0ModelExactNeck_fst_snd hneck.le).2.2.2.2.2)
          have hz4_2 : swarmModelMeridianB.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩))
          have hzeq := C.scaledEmbed_injOn hR4.le hz4_2 hz4_1 hvEq
          have hs1 := s31c_modelExactNeck_open_snd_gt hneck
          have hs2 := v0ModelMeridianB_w1Zero_snd_norm (v, ⟨0, mem_closedBall_self zero_le_one⟩) rfl
          rw [← hzeq, hs2] at hs1; linarith [mem_closedBall_zero_iff.mp v.2]
      · have hu_ge : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ := by
          by_contra hlt; push Not at hlt; exact hqOut (Set.mem_iUnion.mpr ⟨s, u, hlt, rfl⟩)
        rw [hDm_cap s u] at hvEq
        by_cases hv_r1 : ‖(v : Euc 2)‖ ≤ 1 / 2 - r_1
        · exact hThin_ownr1 s u hu_ge ⟨v, hv_r1, hvEq⟩
        · push Not at hv_r1
          obtain ⟨w, hw_eq, hw_sgn⟩ := hThin_to_MBk s u
          rw [hw_eq] at hvEq
          have hpeq := hMBk_inj_outer (show 1 / 2 - r_inj ≤ ‖(v : Euc 2)‖ by linarith)
            (show 1 / 2 - r_inj ≤ ‖(u : Euc 2)‖ by linarith) hvEq
          have hw0 : (w : Euc 2) = 0 := (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hpeq).symm
          cases s <;> simp [hw0] at hw_sgn
  -- Step 6: Localized `χ`, `η_0` for `Ψ_ang`, shear `c_max` at `x₀.1`, and `δ_graph`!
  let A_in : Set M := ⋃ s : Bool, (fun u : ClosedD2 => M_B_thin.disc.framing (u, swarmContractionOffset s)) ''
    {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀}
  have hAin_cpt : IsCompact A_in := isCompact_iUnion fun s =>
    (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
      (M_B_thin.disc.framing.continuous.comp (continuous_id.prodMk continuous_const))
  have hAin_disj_Zns : Disjoint A_in Z_ns :=
    disjoint_iUnion_left.mpr fun s => Set.disjoint_left.mpr fun _ ⟨u, hu, hEq⟩ hns =>
      hThin_ns_in s u hu (hEq.symm ▸ hns)
  obtain ⟨χ, U_fix, δ_loc, hχ_cd, hχ_bd, hχ_one, hχ_out3, hUfix_open, hAin_sub_Ufix, hFix_Ufix,
      hδloc_pos, hδloc_le64, hδloc_mk⟩ :=
    s31c_exists_localScale1_cutoff_and_thresh C hR4 hAin_cpt
      ((hAin_disj_Zns.mono_right (hNS_eq_img k ▸ Set.subset_union_left)).symm)
  let K_MB_34 : Set M := (sep.M_B1 k).disc.core '' {v : ClosedD2 | ‖(v : Euc 2)‖ ≤ 3 / 4}
  have hKMB34_cl : IsClosed K_MB_34 :=
    ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image (sep.M_B1 k).disc.core.continuous).isClosed
  have hBdySlab_disj_KMB34 : Disjoint (C.scaledEmbed '' v0ModelBdySlab) K_MB_34 := by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩ ⟨v, hv34, hvEq⟩
    by_cases hv_half : ‖(v : Euc 2)‖ < 1 / 2
    · exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab k k) ⟨v, hv_half, hvEq⟩
        (hNS_eq_img k ▸ ⟨_, Or.inr ⟨p, ⟨by linarith, hp2⟩, rfl⟩, rfl⟩)
    · have hv_col : (sep.M_B1 k).disc.core v = C.scaledEmbed (swarmModelMeridianB.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
        sep.validMB1.hCollar k (v, ⟨0, mem_closedBall_self zero_le_one⟩) (not_lt.mp hv_half)
      rw [hv_col] at hvEq
      have h4 (q : StandardHandle) : swarmModelMeridianB.framing q ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩))
      have hzeq := C.scaledEmbed_injOn hR4.le (h4 _) (h4 _) hvEq
      have hs1 := v0ModelMeridianB_w1Zero_snd_norm (v, ⟨0, mem_closedBall_self zero_le_one⟩) rfl
      have hs2 := v0ModelMeridianB_w1Zero_snd_norm p hp2
      rw [hzeq, hs2, hp1, mul_one] at hs1
      change ‖(v : Euc 2)‖ ≤ 3 / 4 at hv34; linarith
  let Z_bdy_avoid : Set M := Z_ext_sheets ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪ A_in ∪ Z_MB_other ∪ K_MB_34
  have hZbdy_cl : IsClosed Z_bdy_avoid :=
    (((hZextS_cl.union Qv.Q.S.isClosed_obstacleW).union hAin_cpt.isClosed).union hZMBother_cl).union hKMB34_cl
  have hBdySlab_sub_outer : C.scaledEmbed '' v0ModelBdySlab ⊆
      (sep.M_B1 k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
    rw [hHalfSlab_eq]; exact Set.image_mono v0ModelBdySlab_subset_outerSlab
  have hBdySlab_disj_avoid : Disjoint (C.scaledEmbed '' v0ModelBdySlab) Z_bdy_avoid :=
    Disjoint.union_right
      (Disjoint.union_right
        (Disjoint.union_right
          (Disjoint.union_right
            (hOuter_disj_ZextS.mono_left hBdySlab_sub_outer)
            ((sep.M_B1 k).disc.disjoint_K.mono_left (hBdySlab_sub_outer.trans (Set.image_subset_range _ _))))
          ((hAin_disj_Zns.symm).mono
            (Set.Subset.trans (hNS_eq_img k ▸ Set.image_mono v0ModelBdySlab_subset_neckAndSlab) Set.subset_union_left)
            Subset.rfl))
        (hOuter_disj_ZMBother.mono_left hBdySlab_sub_outer))
      hBdySlab_disj_KMB34
  obtain ⟨η_0, hη0_pos, hη0_le, hη0_clear⟩ :=
    v0_exists_bdySlab_closedThick_avoids_closed C hR4 hZbdy_cl hBdySlab_disj_avoid
  let K_bdy_cl : Set M := C.scaledEmbed '' v0BdyClosedThick η_0
  -- Shear threshold `c_max` centered at `x₀.1` with box width `δ₀ / 2`!
  obtain ⟨c_max, hcmax0, hShear_mk⟩ :=
    s2b_exists_2d_graph_shear4D x₀.1 (δ := δ₀ / 2) (R_mid := 3 / 2) (R_out := 7 / 4)
      (half_pos hδ₀0) (by norm_num) (by norm_num)
  let r_lim : ℝ := min (δ₀ / 8) (c_max / 2)
  have hrlim_pos : 0 < r_lim := lt_min (by positivity) (half_pos hcmax0)
  obtain ⟨δ_graph, hδg_pos, _, hδg_spec⟩ :=
    s31c_exists_shifted_baseGraph_thresh C hR4 hχ_cd hχ_bd hχ_out3 hUF0_open hF0_cd hF0_bij hF0_inj
      hAret_cpt hδ₀0 hε1_pos hrlim_pos
      (fun u hu => hBox3_sub_A (Metric.closedBall_subset_closedBall (by linarith) hu))
      hSlab_sub_UF0 (hNS_cpt k).isClosed
      (fun u huA v hv => hGraph_F0 u v huA.1 (by linarith))
  -- Generic compact-avoids-closed tube helper for `s31cLocalChartPush C χ δ`!
  have hTubePush : ∀ {A B : Set M}, IsCompact A → IsClosed B → Disjoint A B →
      ∃ δ_ab : ℝ, 0 < δ_ab ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ_ab → Disjoint (s31cLocalChartPush C χ δ '' A) B := by
    intro A B hAcpt hBcl hAB
    have hPush_cont := s31cLocalChartPush_continuousOn_Icc C hR4 hχ_cd hχ_bd hχ_out3
    have hLoc : ∀ a ∈ A, ∃ (δ_a : ℝ) (U_a : Set M), 0 < δ_a ∧ IsOpen U_a ∧ a ∈ U_a ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ δ_a → ∀ x ∈ U_a, s31cLocalChartPush C χ t x ∉ B := by
      intro a ha
      have hcw := hPush_cont (0, a) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
      rw [ContinuousWithinAt, s31cLocalChartPush_zero] at hcw
      have hpre : (fun p : ℝ × M => s31cLocalChartPush C χ p.1 p.2) ⁻¹' Bᶜ ∈
          𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.univ] (0, a) := hcw (hBcl.isOpen_compl.mem_nhds (Set.disjoint_left.mp hAB ha))
      rw [mem_nhdsWithin] at hpre
      obtain ⟨W, hW_open, h0a_W, hW_sub⟩ := hpre
      rw [isOpen_prod_iff] at hW_open
      obtain ⟨Vt, Vx, hVt_open, hVx_open, h0_Vt, ha_Vx, hV_sub⟩ := hW_open 0 a h0a_W
      obtain ⟨δ_a, hδa_pos, hδa_sub⟩ := Metric.isOpen_iff.mp hVt_open 0 h0_Vt
      refine ⟨min (1 / 2) (δ_a / 2), Vx, lt_min (by norm_num) (half_pos hδa_pos), hVx_open, ha_Vx,
        fun t ht0 htle x hx => ?_⟩
      have ht_Vt : t ∈ Vt := hδa_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
        exact lt_of_le_of_lt (htle.trans (min_le_right _ _)) (half_lt_self hδa_pos))
      exact hW_sub (⟨hV_sub ⟨ht_Vt, hx⟩, ⟨⟨ht0, (htle.trans (min_le_left _ _)).trans (by norm_num)⟩, trivial⟩⟩ :
        (t, x) ∈ W ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    choose δ_a U_a hδa_pos hUa_open ha_Ua hUa_ok using fun a : A => hLoc a.1 a.2
    obtain ⟨s, hs⟩ := hAcpt.elim_finite_subcover U_a hUa_open
      (fun a ha => Set.mem_iUnion.mpr ⟨⟨a, ha⟩, ha_Ua ⟨a, ha⟩⟩)
    let δ_ab : ℝ := s.fold min (1 / 2 : ℝ) δ_a
    have hspec : 0 < δ_ab ∧ ∀ a ∈ s, δ_ab ≤ δ_a a := by
      have hfold : ∀ t : Finset A, 0 < t.fold min (1 / 2 : ℝ) δ_a ∧ ∀ a ∈ t, t.fold min (1 / 2 : ℝ) δ_a ≤ δ_a a := by
        intro t; induction t using Finset.induction with
        | empty => exact ⟨by norm_num, fun _ ha => (Finset.notMem_empty _ ha).elim⟩
        | insert a t _ ih =>
          rw [Finset.fold_insert_idem]
          refine ⟨lt_min (hδa_pos a) ih.1, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxt
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih.2 x hxt)
      exact hfold s
    refine ⟨δ_ab, hspec.1, fun δ hδ0 hδle => ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨a, haA, rfl⟩
    obtain ⟨p, hp_s, ha_Up⟩ := Set.mem_iUnion₂.mp (hs haA)
    exact hUa_ok p δ hδ0 (hδle.trans (hspec.2 p hp_s)) a ha_Up
  -- Compact `δ > 0` thresholds for `Z_ext`, `stage3WhitneyObstacle`, `Z_MB_all`, `U_poleᶜ` uniqueness, and `B_bad`!
  have hDm_core_mem : ∀ x ∈ Set.range D_m.sphere.core,
      (∃ u ∈ swarmContractionNeck, C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) = x) ∨
      (∃ (s : Bool) (u : ClosedD2), M_B_thin.disc.framing (u, swarmContractionOffset s) = x) := by
    intro x hx; rw [hDm_core_eq] at hx
    rcases hx with (⟨u, hu, hEq⟩ | ⟨u, hEq⟩) | ⟨u, hEq⟩
    · exact Or.inl ⟨u, hu, hEq⟩
    · exact Or.inr ⟨true, u, hEq⟩
    · exact Or.inr ⟨false, u, hEq⟩
  have hDm_disj_Zext : Disjoint (Set.range D_m.sphere.core) Z_ext := by
    rw [Set.disjoint_left]; intro x hx hz
    rcases hDm_core_mem x hx with ⟨u, hu, rfl⟩ | ⟨s, u, rfl⟩
    · exact Set.disjoint_left.mp hNS_disj_Zext (Or.inl ⟨u, hu, rfl⟩) hz
    · exact Set.disjoint_left.mp (hThin_extS s) ⟨u, rfl⟩ (Or.inl (Or.inl hz))
  obtain ⟨δ_ext, hδext_pos, hδext_ok⟩ := hTubePush (isCompact_range D_m.sphere.core.continuous) hZext_cl hDm_disj_Zext
  obtain ⟨δ_obs, hδobs_pos, hδobs_ok⟩ := hTubePush (isCompact_range D_m.sphere.framing.continuous)
    Qv.Q.S.isClosed_obstacleW D_m.sphere.disjoint_K
  obtain ⟨δ_MB, hδMB_pos, hδMB_ok⟩ := hTubePush hKout_cpt hZMBall_cl hKout_disj_MBall
  let K_sheets : Set M := ⋃ s : Bool, Set.range fun u : ClosedD2 => M_B_thin.disc.framing (u, swarmContractionOffset s)
  have hKsh_cpt : IsCompact K_sheets := isCompact_iUnion fun s =>
    isCompact_range (M_B_thin.disc.framing.continuous.comp (continuous_id.prodMk continuous_const))
  have hKsh_disj_Kbs : Disjoint K_sheets K_base_slab :=
    disjoint_iUnion_left.mpr fun s => (hThin_extS s).mono_right Set.subset_union_right
  obtain ⟨δ_shB, hδshB_pos, hδshB_ok⟩ := hTubePush hKsh_cpt hKbs_cpt.isClosed hKsh_disj_Kbs
  let U_pole : Set SphereS2 := {y : SphereS2 | |y.1 2| < 1 / 2 ∧
    cliffRhoSq (swarmBlendNeckShifted (1 / 16) (y.1, 0)) < (cliffR0 / 2) ^ 2}
  have hUpole_open : IsOpen U_pole :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const).inter
      (isOpen_lt (continuous_cliffRhoSq.comp
        ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const)))
        continuous_const)
  have hpole_U : swarmContractionHitPole ∈ U_pole := by
    refine ⟨by simp [swarmContractionHitPole], ?_⟩
    rw [swarmBlendNeckShifted_hitPole (1 / 16)]
    have h0 : cliffRhoSq (DiffTop.cliffordParam 1 (0, 0)) = 0 := by
      have hn1 : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
        have hsq : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
        nlinarith [norm_nonneg (euc4FstCLM (DiffTop.cliffordParam 1 (0, 0)))]
      have hn2 : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
        have hsq : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
        nlinarith [norm_nonneg (euc4SndCLM (DiffTop.cliffordParam 1 (0, 0)))]
      unfold cliffRhoSq; rw [hn1, hn2]; norm_num
    rw [h0]; nlinarith [cliffR0_pos]
  have hAout_disj_W : Disjoint (D_m.sphere.core '' U_poleᶜ) (Set.range (Qv.Q.S.whitney k).core) := by
    rw [Set.disjoint_left]; rintro _ ⟨y, hyU, rfl⟩ ⟨x, hx⟩
    exact hyU ((D_m.unique_whitney_hit k x y hx).2.2 ▸ hpole_U)
  obtain ⟨δ_uniq, hδuniq_pos, hδuniq_ok⟩ := hTubePush
    (hUpole_open.isClosed_compl.isCompact.image D_m.sphere.core.continuous)
    (isCompact_range (Qv.Q.S.whitney k).core.continuous).isClosed hAout_disj_W
  -- Step 7: Pick `δ > 0`, apply `Ψ_δ` and `Ψ_ang`, shrink normal fiber into open `U_ok`!
  let δ_min : ℝ := min (min (min δ_loc δ_graph) (min δ_ext δ_obs))
    (min (min δ_MB δ_shB) (min δ_uniq (min (cliffR0 / 8) (min (1 / 4096) (η_0 / 64)))))
  have hδmin_pos : 0 < δ_min :=
    lt_min (lt_min (lt_min hδloc_pos hδg_pos) (lt_min hδext_pos hδobs_pos))
      (lt_min (lt_min hδMB_pos hδshB_pos) (lt_min hδuniq_pos (lt_min (by linarith [cliffR0_pos])
        (lt_min (by norm_num) (by positivity)))))
  let δ : ℝ := δ_min / 2
  have hδ_pos : 0 < δ := half_pos hδmin_pos
  have hδ_le_min : δ ≤ δ_min := (half_lt_self hδmin_pos).le
  have hδ_le_loc : δ ≤ δ_loc := hδ_le_min.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ_le_graph : δ ≤ δ_graph := hδ_le_min.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ_le_ext : δ ≤ δ_ext := hδ_le_min.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_le_obs : δ ≤ δ_obs := hδ_le_min.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_le_MB : δ ≤ δ_MB := hδ_le_min.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ_le_shB : δ ≤ δ_shB := hδ_le_min.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ_le_uniq : δ ≤ δ_uniq := hδ_le_min.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_le_cliff : δ ≤ cliffR0 / 8 :=
    hδ_le_min.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_le_ang : δ ≤ min (1 / 4096) (η_0 / 64) :=
    hδ_le_min.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ1 : δ < 1 := by linarith [hδ_le_loc, hδloc_le64]
  obtain ⟨Ψ_δ, hΨ_δ⟩ := hδloc_mk δ (by rw [abs_of_pos hδ_pos]; exact hδ_le_loc)
  obtain ⟨φ_ang, hφ_norms, hφ_thick, hφ_ball2, hφ_ns, hφ_capBdy⟩ :=
    v0_exists_tinyBdySlide_diffeo hη0_pos hδ_pos hδ_le_ang
  obtain ⟨Ψ_ang, hΨa_chart, hΨa_fix⟩ := v0_lift_tinyBdySlide_diffeo C hR4 φ_ang hφ_thick hφ_ball2
  have hΨa_fix_avoid : ∀ x ∈ Z_bdy_avoid, Ψ_ang x = x := fun x hx =>
    hΨa_fix x fun hth => Set.disjoint_left.mp hη0_clear
      (Set.image_mono (v0ModelBdySlab_thickening_subset_closedThick η_0) hth) hx
  have hΨδ_obs : Disjoint (Ψ_δ '' Set.range D_m.sphere.framing) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    have hEq : Ψ_δ '' Set.range D_m.sphere.framing = s31cLocalChartPush C χ δ '' Set.range D_m.sphere.framing := by
      ext y; simp [hΨ_δ]
    rw [hEq]; exact hδobs_ok δ hδ_pos.le hδ_le_obs
  obtain ⟨S_mid, hSmid_fr, _, hSmid_reg⟩ :=
    exists_regular_sphere_mapDiffeo_M D_m.sphere Ψ_δ hΨδ_obs D_m.regular
  have hSmid_core (q : SphereS2) : S_mid.core q = Ψ_δ (D_m.sphere.core q) := by
    change S_mid.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _; rw [hSmid_fr]; rfl
  have hΨa_obs : Disjoint (Ψ_ang '' Set.range S_mid.framing) (stage3WhitneyObstacle P Qv.Q.S.F') :=
    v0_diffeo_disj_of_fix Ψ_ang S_mid.disjoint_K fun x hx =>
      hΨa_fix_avoid x (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  obtain ⟨S_raw, hSraw_fr, _, hSraw_reg⟩ :=
    exists_regular_sphere_mapDiffeo_M S_mid Ψ_ang hΨa_obs hSmid_reg
  have hSraw_core (q : SphereS2) : S_raw.core q = Ψ_ang (Ψ_δ (D_m.sphere.core q)) := by
    change S_raw.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _; rw [hSraw_fr, ← hSmid_core]; rfl
  -- Open neighborhood `U_ok := U_star \ (stage3WhitneyObstacle ∪ Z_ext)` containing `Set.range S_raw.core`!
  let U_star : Set M := (C.scaledEmbed '' Metric.ball (0 : Euc4) 3) ∪
    ((sep.M_B1 k).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ < 1 ∧ ‖(p.2 : Euc 2)‖ < 1})
  have hUstar_open : IsOpen U_star :=
    (v0Chart_isOpen_scaledEmbed_ball C (by norm_num) (by nlinarith [C.scale_pos])).union
      (s31c_isOpen_cap_interior_framing (sep.M_B1 k))
  have hUstar_sub : U_star ⊆ C.imgBall ∪ Set.range (sep.M_B1 k).disc.framing := by
    rintro x (⟨z, hz3, rfl⟩ | ⟨p, _, rfl⟩)
    · exact Or.inl (C.scaledEmbed_subset_imgBall hR4.le
        ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) hz3), rfl⟩)
    · exact Or.inr ⟨p, rfl⟩
  have hSraw_disj_Zext : Disjoint (Set.range S_raw.core) Z_ext := by
    have hSmid_disj : Disjoint (Set.range S_mid.core) Z_ext := by
      rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hz
      rw [hSmid_core q, hΨ_δ] at hz
      exact Set.disjoint_left.mp (hδext_ok δ hδ_pos.le hδ_le_ext) ⟨D_m.sphere.core q, ⟨q, rfl⟩, rfl⟩ hz
    have hEq : Set.range S_raw.core = Ψ_ang '' Set.range S_mid.core := by
      ext y; constructor
      · rintro ⟨q, rfl⟩; exact ⟨S_mid.core q, ⟨q, rfl⟩, (hSraw_core q).symm.trans (congrArg Ψ_ang (hSmid_core q).symm)⟩
      · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨q, (hSraw_core q).trans (congrArg Ψ_ang (hSmid_core q).symm)⟩
    rw [hEq]
    exact v0_diffeo_disj_of_fix Ψ_ang hSmid_disj fun x hx =>
      hΨa_fix_avoid x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))))
  have hPush_b2 : ∀ z ∈ Metric.ball (0 : Euc4) 2,
      Ψ_ang (Ψ_δ (C.scaledEmbed z)) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 := by
    intro z hz2
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2)
    have hsc_b2 : s31cLocalScale1 χ δ z ∈ Metric.ball (0 : Euc4) 2 := by
      rw [mem_ball_zero_iff]
      exact (s31cLocalScale1_norm_le hχ_bd hδ_pos.le hδ1.le z).trans_lt (mem_ball_zero_iff.mp hz2)
    have hsc_3 : s31cLocalScale1 χ δ z ∈ Metric.closedBall (0 : Euc4) 3 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hsc_b2)
    rw [hΨ_δ, s31cLocalChartPush_scaledEmbed C hR4 χ δ hz4, hΨa_chart _ hsc_3]
    refine ⟨φ_ang.toEquiv (s31cLocalScale1 χ δ z), ?_, rfl⟩
    rw [mem_ball_zero_iff]
    have hnorm : ‖φ_ang.toEquiv (s31cLocalScale1 χ δ z)‖ = ‖s31cLocalScale1 χ δ z‖ := by
      have h1 := v0_euc4_norm_sq_split (φ_ang.toEquiv (s31cLocalScale1 χ δ z))
      have h2 := v0_euc4_norm_sq_split (s31cLocalScale1 χ δ z)
      rw [(hφ_norms _).1, (hφ_norms _).2] at h1
      nlinarith [norm_nonneg (φ_ang.toEquiv (s31cLocalScale1 χ δ z)), norm_nonneg (s31cLocalScale1 χ δ z)]
    rw [hnorm]; exact mem_ball_zero_iff.mp hsc_b2
  have hSraw_core_sub_Ustar : Set.range S_raw.core ⊆ U_star := by
    rintro _ ⟨q, rfl⟩; rw [hSraw_core q]
    rcases hDm_core_mem (D_m.sphere.core q) ⟨q, rfl⟩ with ⟨u, hu, hEq⟩ | ⟨s, u, hEq⟩
    · rw [← hEq]
      exact Or.inl (Set.image_mono (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3))
        (hPush_b2 _ (v0ModelExactNeck_fst_snd hu).2.2.2.2.2))
    · rw [← hEq]
      by_cases hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
      · rw [hThin_collar (u, swarmContractionOffset s) hu_half]
        exact Or.inl (Set.image_mono (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3))
          (hPush_b2 _ (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩)))
      · push Not at hu_half
        by_cases hu_mid : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
        · obtain ⟨⟨z0, hz0_b2, hz0_eq⟩, _⟩ := hThin_snd s u hu_mid hu_half
          rw [← hz0_eq]
          exact Or.inl (Set.image_mono (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3))
            (hPush_b2 z0 hz0_b2))
        · push Not at hu_mid
          have ha_mem : M_B_thin.disc.framing (u, swarmContractionOffset s) ∈ A_in :=
            Set.mem_iUnion.mpr ⟨s, u, hu_mid.le, rfl⟩
          rw [hΨ_δ, hFix_Ufix δ _ (hAin_sub_Ufix ha_mem), hΨa_fix_avoid _ (Or.inl (Or.inl (Or.inr ha_mem))),
            hThin_const s u hu_mid.le, (sep.M_B1 k).disc.extMap_eq (u, o_s s)]
          refine Or.inr ⟨(u, o_s s), ⟨by linarith, ?_⟩, rfl⟩
          rw [ho_norm]; linarith
  let U_ok : Set M := U_star \ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_ext)
  have hUok_open : IsOpen U_ok := hUstar_open.sdiff (Qv.Q.S.isClosed_obstacleW.union hZext_cl)
  have hSraw_sub_Uok : Set.range S_raw.core ⊆ U_ok := fun x hx =>
    ⟨hSraw_core_sub_Ustar hx, by
      rintro (hK | hZ)
      · exact Set.disjoint_left.mp (S_raw.disjoint_K.mono_left S_raw.range_core_subset) hx hK
      · exact Set.disjoint_left.mp hSraw_disj_Zext hx hZ⟩
  obtain ⟨S_fin, hSfin_core_eq, _, hSfin_reg, hSfin_fr_sub⟩ :=
    s31c_exists_sphere_normalShrink_in_open S_raw hSraw_reg hUok_open hSraw_sub_Uok
  have hSfin_core (q : SphereS2) : S_fin.core q = Ψ_ang (Ψ_δ (D_m.sphere.core q)) :=
    (hSfin_core_eq q).trans (hSraw_core q)
  -- Verify `hSheet_core_eq`, `hDP_in_sheets`, `hFinDP`, `hCore_clear_Zns`, and `hSheet_hits_only`!
  have hSheet_core_eq : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
      S_fin.core (swarmContractionCapParam s u) = (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (u.1, (o_s s).1)) := by
    intro s u hu
    rw [hSfin_core, hDm_cap s u]
    have ha_mem : M_B_thin.disc.framing (u, swarmContractionOffset s) ∈ A_in :=
      Set.mem_iUnion.mpr ⟨s, u, hu, rfl⟩
    rw [hΨ_δ, hFix_Ufix δ _ (hAin_sub_Ufix ha_mem), hΨa_fix_avoid _ (Or.inl (Or.inl (Or.inr ha_mem)))]
    exact hThin_const s u hu
  have hSfin_dp_iff (p₁ p₂ : SphereS2) : S_fin.core p₁ = S_fin.core p₂ ↔ D_m.sphere.core p₁ = D_m.sphere.core p₂ := by
    rw [hSfin_core, hSfin_core]
    exact ⟨fun h => Ψ_δ.toHomeomorph.injective (Ψ_ang.toHomeomorph.injective h), fun h => by rw [h]⟩
  have hSfin_dp_sheets : ∀ p₁ p₂ : SphereS2, p₁ ≠ p₂ → S_fin.core p₁ = S_fin.core p₂ →
      (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₁ = swarmContractionCapParam s u) ∧
      (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₂ = swarmContractionCapParam s u) :=
    fun p₁ p₂ hne hEq => hDm_dp_in_sheets p₁ p₂ hne ((hSfin_dp_iff p₁ p₂).mp hEq)
  have hSfin_finDP : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ S_fin.core p.1 = S_fin.core p.2}.Finite := by
    have hEq : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ S_fin.core p.1 = S_fin.core p.2} =
        {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ D_m.sphere.core p.1 = D_m.sphere.core p.2} := by
      ext ⟨p₁, p₂⟩; simp only [mem_ofPred_eq, hSfin_dp_iff]
    rw [hEq]; exact hDm_dp_fin
  -- Helper: `Ψ_ang (Ψ_δ (C.scaledEmbed z))` for `z ∈ v0ModelNeckAndSlab` equals `C.scaledEmbed (φ_ang (v0Scale1 δ z))`!
  have hPush_NS_eq : ∀ z ∈ v0ModelNeckAndSlab,
      Ψ_ang (Ψ_δ (C.scaledEmbed z)) = C.scaledEmbed (φ_ang.toEquiv (v0Scale1 δ z)) := fun z hz => by
    have hz2 : z ∈ Metric.ball (0 : Euc4) 2 := v0ModelNeckAndSlab_subset_ball2 hz
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2)
    have hsc_eq : s31cLocalScale1 χ δ z = v0Scale1 δ z :=
      s31cLocalScale1_eq_v0Scale1_of_one δ (hχ_one z hz) (mem_ball_zero_iff.mp hz2).le
    have hv3 : v0Scale1 δ z ∈ Metric.closedBall (0 : Euc4) 3 := by
      rw [mem_closedBall_zero_iff]
      exact ((v0Scale1_norm_le hδ_pos.le hδ1.le z).trans (mem_ball_zero_iff.mp hz2).le).trans (by norm_num)
    rw [hΨ_δ, s31cLocalChartPush_scaledEmbed C hR4 χ δ hz4, hsc_eq, hΨa_chart _ hv3]
  -- `Set.range S_fin.core` avoids `Z_ns = exactNeckAndSlab Qv k ∪ v0AllCapBdy Qv`!
  have hSfin_disj_Zns : Disjoint (Set.range S_fin.core) Z_ns := by
    have hNS_model_clear : ∀ z ∈ v0ModelNeckAndSlab, Ψ_ang (Ψ_δ (C.scaledEmbed z)) ∉ Z_ns := by
      intro z hz hmem
      rw [hPush_NS_eq z hz] at hmem
      set w := φ_ang.toEquiv (v0Scale1 δ z)
      have hz2 : z ∈ Metric.ball (0 : Euc4) 2 := v0ModelNeckAndSlab_subset_ball2 hz
      have hz'_b2 : v0Scale1 δ z ∈ Metric.ball (0 : Euc4) 2 := by
        rw [mem_ball_zero_iff]; exact (v0Scale1_norm_le hδ_pos.le hδ1.le z).trans_lt (mem_ball_zero_iff.mp hz2)
      have hw_norm : ‖w‖ = ‖v0Scale1 δ z‖ := by
        have h1 := v0_euc4_norm_sq_split w; have h2 := v0_euc4_norm_sq_split (v0Scale1 δ z)
        rw [(hφ_norms _).1, (hφ_norms _).2] at h1; nlinarith [norm_nonneg w, norm_nonneg (v0Scale1 δ z)]
      have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (by rw [mem_ball_zero_iff, hw_norm]; exact mem_ball_zero_iff.mp hz'_b2))
      rcases hmem with hns | hcap
      · obtain ⟨w', hw', hw'Eq⟩ := (hNS_eq_img k) ▸ hns
        have hw'4 : w' ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelNeckAndSlab_subset_ball2 hw'))
        exact hφ_ns z hz (by change w ∈ v0ModelNeckAndSlab; rwa [C.scaledEmbed_injOn hR4.le hw4 hw'4 hw'Eq.symm])
      · rcases Set.mem_iUnion.mp hcap with ⟨m, ⟨p, hp⟩ | ⟨p, hp⟩⟩
        · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map p =
              (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianA.framing p.1) := by
            rw [hLift.basisA_map_eq m p]; exact congrArg _ (swarmModelMeridianA.agrees_boundary p).symm
          have hp4 : swarmModelMeridianA.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩))
          by_cases hmk : m = k
          · subst m; exact (hφ_capBdy z hz p).2 (C.scaledEmbed_injOn hR4.le hw4 hp4 (hp.symm.trans hp_eq))
          · exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hmk))
              (C.scaledEmbed_subset_imgBall hR4.le ⟨w, hw4, rfl⟩)
              (hp ▸ hp_eq ▸ (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hp4, rfl⟩)
        · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map p =
              (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
            rw [hLift.basisB_map_eq m p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
          have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
          by_cases hmk : m = k
          · subst m; exact (hφ_capBdy z hz p).1 (C.scaledEmbed_injOn hR4.le hw4 hp4 (hp.symm.trans hp_eq))
          · exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hmk))
              (C.scaledEmbed_subset_imgBall hR4.le ⟨w, hw4, rfl⟩)
              (hp ▸ hp_eq ▸ (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hp4, rfl⟩)
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hmem; rw [hSfin_core q] at hmem
    rcases hDm_core_mem (D_m.sphere.core q) ⟨q, rfl⟩ with ⟨u, hu, hEq⟩ | ⟨s, u, hEq⟩
    · rw [← hEq] at hmem; exact hNS_model_clear _ (Or.inl ⟨u, hu, rfl⟩) hmem
    · rw [← hEq] at hmem
      by_cases hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
      · rw [hThin_collar (u, swarmContractionOffset s) hge] at hmem
        exact hNS_model_clear _ (Or.inr ⟨(u, swarmContractionOffset s), ⟨hge, by cases s <;> simp [swarmContractionOffset]⟩, rfl⟩) hmem
      · push Not at hge
        by_cases hmid : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
        · obtain ⟨⟨z0, hz0_b2, hz0_eq⟩, hz0_snd⟩ := hThin_snd s u hmid hge
          have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz0_b2)
          rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz0_snd
          have hsc_b2 : s31cLocalScale1 χ δ z0 ∈ Metric.ball (0 : Euc4) 2 := by
            rw [mem_ball_zero_iff]; exact (s31cLocalScale1_norm_le hχ_bd hδ_pos.le hδ1.le z0).trans_lt (mem_ball_zero_iff.mp hz0_b2)
          have hsc_3 : s31cLocalScale1 χ δ z0 ∈ Metric.closedBall (0 : Euc4) 3 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hsc_b2)
          rw [← hz0_eq, hΨ_δ, s31cLocalChartPush_scaledEmbed C hR4 χ δ hz0_4, hΨa_chart _ hsc_3] at hmem
          set w := φ_ang.toEquiv (s31cLocalScale1 χ δ z0)
          have hw_norm : ‖w‖ = ‖s31cLocalScale1 χ δ z0‖ := by
            have h1 := v0_euc4_norm_sq_split w; have h2 := v0_euc4_norm_sq_split (s31cLocalScale1 χ δ z0)
            rw [(hφ_norms _).1, (hφ_norms _).2] at h1; nlinarith [norm_nonneg w, norm_nonneg (s31cLocalScale1 χ δ z0)]
          have hw_b2 : w ∈ Metric.ball (0 : Euc4) 2 := by
            rw [mem_ball_zero_iff, hw_norm]; exact mem_ball_zero_iff.mp hsc_b2
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hw_b2)
          have hw_snd : ‖euc4SndCLM w‖ < 63 / 128 := by
            rw [(hφ_norms _).2, s31cLocalScale1_snd]; exact hz0_snd
          rcases hmem with hns | hcap
          · obtain ⟨w', hw', hw'Eq⟩ := (hNS_eq_img k) ▸ hns
            have hw'4 : w' ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (v0ModelNeckAndSlab_subset_ball2 hw'))
            have h63 := (v0ModelNeckAndSlab_norm_bounds hw').2
            rw [← C.scaledEmbed_injOn hR4.le hw4 hw'4 hw'Eq.symm] at h63; linarith
          · rcases Set.mem_iUnion.mp hcap with ⟨m, hm⟩
            have hrho_ne : cliffRhoSq w ≠ cliffR0 ^ 2 := by
              unfold cliffRhoSq cliffR0; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              have h1 : (65 / 128 : ℝ) < 1 - ‖euc4SndCLM w‖ := by linarith
              nlinarith [sq_nonneg (1 - ‖euc4FstCLM w‖), norm_nonneg (euc4SndCLM w)]
            exact v0_scaledEmbed_disj_all_capBdy_of_cliffRhoSq_ne Qv hLift hCorner_pw k hw_b2 hrho_ne m hm
        · push Not at hmid
          have ha_mem : M_B_thin.disc.framing (u, swarmContractionOffset s) ∈ A_in :=
            Set.mem_iUnion.mpr ⟨s, u, hmid.le, rfl⟩
          rw [hΨ_δ, hFix_Ufix δ _ (hAin_sub_Ufix ha_mem), hΨa_fix_avoid _ (Or.inl (Or.inl (Or.inr ha_mem)))] at hmem
          exact hThin_ns_in s u hmid.le hmem
  -- Every hit of `S_fin.core` with any `(sep.M_B1 m).disc.core` lies strictly inside `O_in`!
  have hSheet_hits_only : ∀ (m : Qv.Q.S.κ) (q : SphereS2) (v : ClosedD2),
      S_fin.core q = (sep.M_B1 m).disc.core v →
        ∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ q = swarmContractionCapParam s u := by
    intro m q v hEq
    by_contra hnot
    have hqOut : q ∈ O_inᶜ := fun hO => by
      rcases Set.mem_iUnion.mp hO with ⟨s, u, hu, rfl⟩; exact hnot ⟨s, u, hu, rfl⟩
    have hSmid_not_MBall : Ψ_δ (D_m.sphere.core q) ∉ Z_MB_all := fun hZ =>
      Set.disjoint_left.mp (hδMB_ok δ hδ_pos.le hδ_le_MB) ⟨D_m.sphere.core q, ⟨q, hqOut, rfl⟩, (hΨ_δ _).symm⟩ hZ
    rw [hSfin_core q] at hEq
    by_cases hmk : m = k
    · subst m
      by_cases hv34 : ‖(v : Euc 2)‖ ≤ 3 / 4
      · have hfix := hΨa_fix_avoid ((sep.M_B1 k).disc.core v) (Or.inr ⟨v, hv34, rfl⟩)
        have hmid_eq := Ψ_ang.toHomeomorph.injective (hEq.trans hfix.symm)
        exact hSmid_not_MBall (Or.inr ⟨v, hmid_eq.symm⟩)
      · push Not at hv34
        have hv_half : (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ := by linarith
        have hv_col : (sep.M_B1 k).disc.core v =
            C.scaledEmbed (swarmModelMeridianB.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
          sep.validMB1.hCollar k (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv_half
        rw [hv_col] at hEq
        have hv4 : swarmModelMeridianB.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩))
        have hv_fst : ‖euc4FstCLM (swarmModelMeridianB.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩))‖ = 1 :=
          SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm _ rfl
        have hv_snd : ‖euc4SndCLM (swarmModelMeridianB.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩))‖ = (63 / 64 : ℝ) * ‖(v : Euc 2)‖ :=
          v0ModelMeridianB_w1Zero_snd_norm _ rfl
        rcases hSphere_cases q with hneck | ⟨s, u, rfl⟩
        · rw [hDm_neck q hneck.le, hPush_NS_eq _ (Or.inl ⟨q, hneck.le, rfl⟩)] at hEq
          have hz2 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.ball (0 : Euc4) 2 :=
            (v0ModelExactNeck_fst_snd hneck.le).2.2.2.2.2
          have hw4 : φ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0))) ∈ Metric.closedBall (0 : Euc4) 4 := by
            rw [mem_closedBall_zero_iff]
            have h1 := v0_euc4_norm_sq_split (φ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0))))
            have h2 := v0_euc4_norm_sq_split (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)))
            rw [(hφ_norms _).1, (hφ_norms _).2] at h1
            have hle := (v0Scale1_norm_le hδ_pos.le hδ1.le _).trans (mem_ball_zero_iff.mp hz2).le
            nlinarith [norm_nonneg (φ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)))),
              norm_nonneg (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)))]
          have hzeq := C.scaledEmbed_injOn hR4.le hw4 hv4 hEq
          have hf_eq := congrArg (fun z => ‖euc4FstCLM z‖) hzeq
          rw [(hφ_norms _).1, v0Scale1_fst_of_le2 δ (mem_ball_zero_iff.mp hz2).le, norm_smul,
            Real.norm_of_nonneg (by linarith : 0 ≤ 1 - δ), (v0ModelExactNeck_fst_snd hneck.le).2.1, hv_fst] at hf_eq
          have hr1_le1 : swarmR1 (q.1 2) ≤ 1 := (swarmR1_bounds _).2
          nlinarith [(swarmR1_bounds (q.1 2)).1]
        · have hu_ge : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ := by
            by_contra hlt; push Not at hlt; exact hnot ⟨s, u, hlt, rfl⟩
          rw [hDm_cap s u] at hEq
          by_cases hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
          · rw [hThin_collar (u, swarmContractionOffset s) hu_half,
              hPush_NS_eq _ (Or.inr ⟨(u, swarmContractionOffset s), ⟨hu_half, by cases s <;> simp [swarmContractionOffset]⟩, rfl⟩)] at hEq
            have hz2 : swarmModelMeridianB.framing (u, swarmContractionOffset s) ∈ Metric.ball (0 : Euc4) 2 :=
              swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩
            have hw4 : φ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing (u, swarmContractionOffset s))) ∈ Metric.closedBall (0 : Euc4) 4 := by
              rw [mem_closedBall_zero_iff]
              have h1 := v0_euc4_norm_sq_split (φ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing (u, swarmContractionOffset s))))
              have h2 := v0_euc4_norm_sq_split (v0Scale1 δ (swarmModelMeridianB.framing (u, swarmContractionOffset s)))
              rw [(hφ_norms _).1, (hφ_norms _).2] at h1
              have hle := (v0Scale1_norm_le hδ_pos.le hδ1.le _).trans (mem_ball_zero_iff.mp hz2).le
              nlinarith [norm_nonneg (φ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing (u, swarmContractionOffset s)))),
                norm_nonneg (v0Scale1 δ (swarmModelMeridianB.framing (u, swarmContractionOffset s)))]
            have hzeq := C.scaledEmbed_injOn hR4.le hw4 hv4 hEq
            have hf_eq := congrArg (fun z => ‖euc4FstCLM z‖) hzeq
            rw [(hφ_norms _).1, v0Scale1_fst_of_le2 δ (mem_ball_zero_iff.mp hz2).le, norm_smul,
              Real.norm_of_nonneg (by linarith : 0 ≤ 1 - δ),
              SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm _ (by cases s <;> simp [swarmContractionOffset]),
              hv_fst] at hf_eq
            linarith
          · push Not at hu_half
            obtain ⟨⟨z0, hz0_b2, hz0_eq⟩, hz0_snd⟩ := hThin_snd s u hu_ge hu_half
            have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz0_b2)
            rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz0_snd
            have hsc_b2 : s31cLocalScale1 χ δ z0 ∈ Metric.ball (0 : Euc4) 2 := by
              rw [mem_ball_zero_iff]; exact (s31cLocalScale1_norm_le hχ_bd hδ_pos.le hδ1.le z0).trans_lt (mem_ball_zero_iff.mp hz0_b2)
            have hsc_3 : s31cLocalScale1 χ δ z0 ∈ Metric.closedBall (0 : Euc4) 3 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hsc_b2)
            rw [← hz0_eq, hΨ_δ, s31cLocalChartPush_scaledEmbed C hR4 χ δ hz0_4, hΨa_chart _ hsc_3] at hEq
            have hw4 : φ_ang.toEquiv (s31cLocalScale1 χ δ z0) ∈ Metric.closedBall (0 : Euc4) 4 := by
              rw [mem_closedBall_zero_iff]
              have h1 := v0_euc4_norm_sq_split (φ_ang.toEquiv (s31cLocalScale1 χ δ z0))
              have h2 := v0_euc4_norm_sq_split (s31cLocalScale1 χ δ z0)
              rw [(hφ_norms _).1, (hφ_norms _).2] at h1
              have hle := (mem_ball_zero_iff.mp hsc_b2).le
              nlinarith [norm_nonneg (φ_ang.toEquiv (s31cLocalScale1 χ δ z0)), norm_nonneg (s31cLocalScale1 χ δ z0)]
            have hzeq := C.scaledEmbed_injOn hR4.le hw4 hv4 hEq
            have hs_eq := congrArg (fun z => ‖euc4SndCLM z‖) hzeq
            rw [(hφ_norms _).2, s31cLocalScale1_snd, hv_snd] at hs_eq
            linarith
    · have hfix := hΨa_fix_avoid ((sep.M_B1 m).disc.core v) (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, v, rfl⟩)))
      have hmid_eq := Ψ_ang.toHomeomorph.injective (hEq.trans hfix.symm)
      exact hSmid_not_MBall (Or.inl (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, v, hmid_eq.symm⟩))
  -- Step 8: Straighten the shifted base graph `a_δ` via `Φ_1` (centered at `x₀.1`!) and invert `D_m` smoothly to `γ_punc`!
  obtain ⟨a_δ, V_δ, haδ_cd, haδ_bd, hVsymm_norm, hEq_push, hGraph_δ⟩ :=
    hδg_spec δ hδ_pos.le hδ_le_graph Ψ_δ hΨ_δ
  -- Identify `x_hit := ⟨a_δ 0, ...⟩` and prove `F₀ (a_δ 0, 0) = S_fin.core swarmContractionHitPole`!
  have ha0_dist : ‖a_δ 0 - x₀.1‖ ≤ δ₀ / 8 := (haδ_bd 0).trans (min_le_left _ _)
  have ha0_box4 : a_δ 0 ∈ Metric.ball x₀.1 (4 * δ₀) := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hx_hit_inner : ‖a_δ 0‖ < 1 / 2 := by
    have htri : ‖a_δ 0‖ ≤ ‖a_δ 0 - x₀.1‖ + ‖x₀.1‖ := by simpa [sub_add_cancel] using norm_add_le (a_δ 0 - x₀.1) x₀.1
    linarith [ownProbe.hx₀_band k, Qv.Q.bandStart_lt_half k]
  let x_hit : ClosedD2 := ⟨a_δ 0, mem_closedBall_zero_iff.mpr (by linarith)⟩
  have hx_hit_ret : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖(x_hit : Euc 2) - (S1.C k).u j‖ :=
    (hBox4_ret (a_δ 0) ha0_box4).2
  -- Build the single tiny shear `Φ_1` centered at `x₀.1` with `Δ₁ v := a_δ v - x_hit.1`!
  let Δ₁ : Euc 2 → Euc 2 := fun v => a_δ v - x_hit.1
  have hΔ1_cd : ContDiff ℝ ∞ Δ₁ := haδ_cd.sub contDiff_const
  have hΔ1_bd : ∀ v : Euc 2, ‖v‖ ≤ 7 / 4 → ‖Δ₁ v‖ ≤ c_max := fun v _ => by
    have htri : ‖a_δ v - a_δ 0‖ ≤ ‖a_δ v - x₀.1‖ + ‖a_δ 0 - x₀.1‖ := by
      have h := norm_add_le (a_δ v - x₀.1) (x₀.1 - a_δ 0)
      rw [sub_add_sub_cancel, norm_sub_rev x₀.1 (a_δ 0)] at h; exact h
    have h1 : ‖a_δ v - x₀.1‖ ≤ c_max / 2 := (haδ_bd v).trans (min_le_right _ _)
    have h2 : ‖a_δ 0 - x₀.1‖ ≤ c_max / 2 := (haδ_bd 0).trans (min_le_right _ _)
    change ‖a_δ v - a_δ 0‖ ≤ c_max; linarith
  obtain ⟨Φ_1, hΦ1_snd, hΦ1_out, hΦ1_in⟩ := hShear_mk hΔ1_cd hΔ1_bd
  have hΦ1_out_ball : ∀ u v : Euc 2, u ∉ Metric.ball x₀.1 (3 * δ₀) →
      Φ_1.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := fun u v hu => by
    apply hΦ1_out; intro ⟨h0, h1, _⟩; apply hu
    change u 0 ∈ Set.Ioo (x₀.1 0 - 3 * (δ₀ / 2)) (x₀.1 0 + 3 * (δ₀ / 2)) at h0
    change u 1 ∈ Set.Ioo (x₀.1 1 - 3 * (δ₀ / 2)) (x₀.1 1 + 3 * (δ₀ / 2)) at h1
    rw [Metric.mem_ball, dist_eq_norm]
    have h0' : |u 0 - x₀.1 0| < 3 * (δ₀ / 2) := abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have h1' : |u 1 - x₀.1 1| < 3 * (δ₀ / 2) := abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hsq : ‖u - x₀.1‖ ^ 2 = (u 0 - x₀.1 0) ^ 2 + (u 1 - x₀.1 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have h0sq : (u 0 - x₀.1 0) ^ 2 < (3 * (δ₀ / 2)) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 0 - x₀.1 0)]
    have h1sq : (u 1 - x₀.1 1) ^ 2 < (3 * (δ₀ / 2)) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1 - x₀.1 1)]
    nlinarith [norm_nonneg (u - x₀.1)]
  have hΦ1_at_xhit : ∀ v : Euc 2, ‖v‖ ≤ 3 / 2 →
      Φ_1.toEquiv (euc2ProdToEuc4 (x_hit.1, v)) = euc2ProdToEuc4 (a_δ v, v) := fun v hv => by
    have h0 : x_hit.1 0 ∈ Set.Icc (x₀.1 0 - (δ₀ / 2) / 2) (x₀.1 0 + (δ₀ / 2) / 2) := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x_hit.1 - x₀.1) 0).trans ha0_dist
      simp only [PiLp.sub_apply] at h; rcases abs_le.mp h with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    have h1 : x_hit.1 1 ∈ Set.Icc (x₀.1 1 - (δ₀ / 2) / 2) (x₀.1 1 + (δ₀ / 2) / 2) := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x_hit.1 - x₀.1) 1).trans ha0_dist
      simp only [PiLp.sub_apply] at h; rcases abs_le.mp h with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    simpa [Δ₁, add_sub_cancel] using hΦ1_in x_hit.1 v h0 h1 hv
  have hΦ1_pres_A : ∀ u v : Euc 2,
      euc4FstCLM (Φ_1.toEquiv (euc2ProdToEuc4 (u, v))) ∈ A_ret ↔ u ∈ A_ret := fun u v => by
    by_cases h3 : u ∈ Metric.ball x₀.1 (3 * δ₀)
    · have huA : u ∈ A_ret := hBox3_sub_A (Metric.ball_subset_closedBall h3)
      have hu'_ball : euc4FstCLM (Φ_1.toEquiv (euc2ProdToEuc4 (u, v))) ∈ Metric.ball x₀.1 (3 * δ₀) := by
        by_contra hout
        set u' := euc4FstCLM (Φ_1.toEquiv (euc2ProdToEuc4 (u, v)))
        have hEq : Φ_1.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u', v) := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ_1.toEquiv (euc2ProdToEuc4 (u, v)))]
          exact congrArg euc2ProdToEuc4 (Prod.ext rfl (by rw [hΦ1_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]))
        have hinj := Φ_1.toEquiv.injective (hEq.trans (hΦ1_out_ball u' v hout).symm)
        have huu' : u = u' := by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM hinj
        exact hout (huu' ▸ h3)
      exact ⟨fun _ => huA, fun _ => hBox3_sub_A (Metric.ball_subset_closedBall hu'_ball)⟩
    · rw [hΦ1_out_ball u v h3]; simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  let Φ_str : SmoothEucDiffeo 4 := Φ_1.trans Φ₀
  let r_str_box : ℝ := 7 * δ₀ / 2
  have hΦstr_snd (z : Euc4) : euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z := by
    change euc4SndCLM (Φ₀.toEquiv (Φ_1.toEquiv z)) = _; rw [hΦ₀_snd, hΦ1_snd]
  have hΦstr_fix_out : ∀ u v : Euc 2, u ∉ Metric.ball x_hit.1 r_str_box →
      Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := fun u v hu => by
    have hu_not3 : u ∉ Metric.ball x₀.1 (3 * δ₀) := fun h3 => hu (by
      rw [Metric.mem_ball, dist_eq_norm] at h3 ⊢
      have htri : ‖u - x_hit.1‖ ≤ ‖u - x₀.1‖ + ‖x₀.1 - x_hit.1‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (u - x₀.1) (x₀.1 - x_hit.1)
      rw [norm_sub_rev] at htri; dsimp only [r_str_box]; linarith)
    change Φ₀.toEquiv (Φ_1.toEquiv (euc2ProdToEuc4 (u, v))) = _
    rw [hΦ1_out_ball u v hu_not3, hΦ₀_out u v fun h => hu_not3 h.1]
  have hBox_ret : ∀ u : Euc 2, u ∈ Metric.closedBall x_hit.1 r_str_box →
      ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u - (S1.C k).u j‖ := fun u hu => by
    refine hBox4_ret u ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖u - x₀.1‖ ≤ ‖u - x_hit.1‖ + ‖x_hit.1 - x₀.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (u - x_hit.1) (x_hit.1 - x₀.1)
    have h1 : ‖u - x_hit.1‖ ≤ 7 * δ₀ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm, r_str_box] using hu
    linarith
  let ε_punc : ℝ := ε_1 / 3
  have hεpunc_pos : 0 < ε_punc := by positivity
  have hεpunc_lt : ε_punc < 1 / 4 := by dsimp only [ε_punc]; linarith
  let U_ret : Set Euc4 := Φ_1.toEquiv ⁻¹' U_F0
  have hUret_open : IsOpen U_ret := hUF0_open.preimage Φ_1.contDiff_toFun.continuous
  have hUret_sub : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩
    change Φ_1.toEquiv (euc2ProdToEuc4 (u, v)) ∈ U_F0
    have hEq : Φ_1.toEquiv (euc2ProdToEuc4 (u, v)) =
        euc2ProdToEuc4 (euc4FstCLM (Φ_1.toEquiv (euc2ProdToEuc4 (u, v))), v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ_1.toEquiv (euc2ProdToEuc4 (u, v)))]
      exact congrArg euc2ProdToEuc4 (Prod.ext rfl (by rw [hΦ1_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]))
    rw [hEq]
    exact hSlab_sub_UF0 ⟨(_, v), ⟨(hΦ1_pres_A u v).mpr huA,
      mem_closedBall_zero_iff.mpr (by dsimp only [ε_punc] at hv; linarith [mem_closedBall_zero_iff.mp hv])⟩, rfl⟩
  have hFstr_eq : F_base ∘ Φ_str.toEquiv = F₀ ∘ Φ_1.toEquiv := rfl
  have hFstr_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_base ∘ Φ_str.toEquiv) U_ret :=
    hF0_cd.comp Φ_1.contDiff_toFun.contMDiff.contMDiffOn (fun _ hz => hz)
  have hFstr_bij : ∀ z ∈ U_ret, Function.Bijective (fderiv ℝ (chartAt Euc4 ((F_base ∘ Φ_str.toEquiv) z) ∘
      (F_base ∘ Φ_str.toEquiv)) z) := fun z hz => by
    let e := chartAt Euc4 (F₀ (Φ_1.toEquiv z))
    have heF : ContDiffAt ℝ ∞ (e ∘ F₀) (Φ_1.toEquiv z) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _
          (hF0_cd.contMDiffAt (hUF0_open.mem_nhds hz)))
    have hcomp : fderiv ℝ (e ∘ (F₀ ∘ Φ_1.toEquiv)) z =
        (fderiv ℝ (e ∘ F₀) (Φ_1.toEquiv z)).comp (fderiv ℝ Φ_1.toEquiv z) :=
      fderiv_comp z (heF.differentiableAt (by simp)) (Φ_1.contDiff_toFun.differentiable (by simp) z)
    change Function.Bijective (fderiv ℝ (e ∘ (F₀ ∘ Φ_1.toEquiv)) z)
    rw [hcomp]
    have hΦ1_bij : Function.Bijective (fderiv ℝ Φ_1.toEquiv z) := by
      have h1 := fderiv_comp (Φ_1.toEquiv z) (Φ_1.contDiff_toFun.differentiable (by simp) z)
        (Φ_1.contDiff_invFun.differentiable (by simp) (Φ_1.toEquiv z))
      have h2 := fderiv_comp z (Φ_1.contDiff_invFun.differentiable (by simp) (Φ_1.toEquiv z))
        (Φ_1.contDiff_toFun.differentiable (by simp) z)
      have hleft : (fun w => Φ_1.toEquiv.symm (Φ_1.toEquiv w)) = id := funext Φ_1.toEquiv.left_inv
      have hright : (fun w => Φ_1.toEquiv (Φ_1.toEquiv.symm w)) = id := funext Φ_1.toEquiv.right_inv
      rw [hleft, fderiv_id] at h2; rw [hright, fderiv_id] at h1
      exact ⟨fun a b hab => by
          have := congrArg (fderiv ℝ Φ_1.toEquiv.symm (Φ_1.toEquiv z)) hab
          simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h2).symm.trans
            (this.trans (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h2)),
        fun y => ⟨fderiv ℝ Φ_1.toEquiv.symm (Φ_1.toEquiv z) y, by
          simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) h1).symm⟩⟩
    exact (hF0_bij (Φ_1.toEquiv z) hz).comp hΦ1_bij
  have hFstr_inj : Set.InjOn (F_base ∘ Φ_str.toEquiv) U_ret := fun z₁ hz₁ z₂ hz₂ hEq =>
    Φ_1.toEquiv.injective (hF0_inj hz₁ hz₂ hEq)
  -- Smooth neck preimage `q_0 : ball 0 (1 + 7*ε_1/4) → SphereS2` of `w ↦ F₀ (x₀.1, w)` under `D_m.sphere.core`!
  let U_w : Set (Euc 2) := Metric.ball (0 : Euc 2) (1 + (7 / 4) * ε_1)
  have hx₀_A : x₀.1 ∈ A_ret := hBox3_sub_A (mem_closedBall_self (by linarith))
  have hUw_sub_UF0 : ∀ w ∈ U_w, euc2ProdToEuc4 (x₀.1, w) ∈ U_F0 := fun w hw =>
    hSlab_sub_UF0 ⟨(x₀.1, w), ⟨hx₀_A, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hw])⟩, rfl⟩
  let f_w : Euc 2 → M := fun w => F₀ (euc2ProdToEuc4 (x₀.1, w))
  have hfw_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_w U_w :=
    hF0_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffOn hUw_sub_UF0
  have hfw_imm : ∀ w ∈ U_w, Function.Injective (fderiv ℝ (chartAt Euc4 (f_w w) ∘ f_w) w) := fun w hw => by
    let e := chartAt Euc4 (f_w w)
    let emb : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
    have hemb_inj : Function.Injective emb := fun a b hab => by
      simpa [emb, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4SndCLM hab
    have hshift : HasFDerivAt (fun v : Euc 2 => euc2ProdToEuc4 (x₀.1, v)) emb w := by
      have hEq : (fun v : Euc 2 => euc2ProdToEuc4 (x₀.1, v)) = fun v => euc2ProdToEuc4 (x₀.1, 0) + emb v := by
        ext v i; fin_cases i <;> simp [emb, euc2ProdToEuc4CLM, euc2ProdToEuc4]
      rw [hEq]; exact emb.hasFDerivAt.const_add _
    have heF : ContDiffAt ℝ ∞ (e ∘ F₀) (euc2ProdToEuc4 (x₀.1, w)) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _
          (hF0_cd.contMDiffAt (hUF0_open.mem_nhds (hUw_sub_UF0 w hw))))
    have hcomp : fderiv ℝ (e ∘ f_w) w = (fderiv ℝ (e ∘ F₀) (euc2ProdToEuc4 (x₀.1, w))).comp emb :=
      ((heF.differentiableAt (by simp)).hasFDerivAt.comp w hshift).fderiv
    rw [hcomp]; exact (hF0_bij _ (hUw_sub_UF0 w hw)).1.comp hemb_inj
  have hfw_inj : Set.InjOn f_w U_w := fun w₁ hw₁ w₂ hw₂ hEq => by
    have hzeq := hF0_inj (hUw_sub_UF0 w₁ hw₁) (hUw_sub_UF0 w₂ hw₂) hEq
    simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4SndCLM hzeq
  have hDm_neck_inj : Set.InjOn D_m.sphere.core swarmContractionNeck := fun y₁ hy₁ y₂ hy₂ hEq => by
    rw [hDm_neck y₁ hy₁, hDm_neck y₂ hy₂] at hEq
    have hz4 (y : SphereS2) (hy : y ∈ swarmContractionNeck) :
        swarmBlendNeckShifted (1 / 16) (y.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelExactNeck_fst_snd hy).2.2.2.2.2)
    exact s31c_modelExactNeck_injOn hy₁ hy₂ (C.scaledEmbed_injOn hR4.le (hz4 y₁ hy₁) (hz4 y₂ hy₂) hEq)
  have hfw_hit : ∀ w ∈ U_w, ∃ y : SphereS2, |y.1 2| < 1 / 2 ∧ D_m.sphere.core y = f_w w := fun w hw => by
    have hNS : f_w w ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k :=
      (hGraph_F0 x₀.1 w hx₀_A.1 (by linarith [mem_ball_zero_iff.mp hw])).mpr rfl
    rcases hNS with ⟨y, hy_neck, hy_eq⟩ | hOS
    · refine ⟨y, ?_, (hDm_neck y hy_neck).trans hy_eq⟩
      by_contra hnot
      have habs : |y.1 2| = 1 / 2 := le_antisymm hy_neck (not_lt.mp hnot)
      rcases hSphere_cases y with hlt | ⟨s, u, rfl⟩
      · exact hnot hlt
      · have hmem_Kbs : f_w w ∈ K_base_slab :=
          ⟨euc2ProdToEuc4 (x₀.1, w), ⟨(x₀.1, w), ⟨hx₀_A, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hw])⟩, rfl⟩, rfl⟩
        have hmem_sh : f_w w ∈ K_sheets := by
          rw [← hy_eq, ← hDm_neck _ hy_neck, hDm_cap s u]; exact Set.mem_iUnion.mpr ⟨s, u, rfl⟩
        exact Set.disjoint_left.mp hKsh_disj_Kbs hmem_sh hmem_Kbs
    · exfalso
      have hmem_Kbs : f_w w ∈ K_base_slab :=
        ⟨euc2ProdToEuc4 (x₀.1, w), ⟨(x₀.1, w), ⟨hx₀_A, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hw])⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hKbs_disj_OS hmem_Kbs hOS
  obtain ⟨q_0, hq0_norm, hq0_cd, hq0_neck, hq0_inj, hq0_imm, hq0_core⟩ :=
    s31c_exists_smooth_neck_preimage D_m.sphere D_m.regular hDm_neck_inj Metric.isOpen_ball hfw_cd hfw_imm hfw_inj hfw_hit
  let γ_punc : Euc 2 → Euc 3 := q_0 ∘ V_δ.toEquiv.symm
  have hVsymm_in_Uw : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → V_δ.toEquiv.symm v ∈ U_w := fun v hv => by
    rw [mem_ball_zero_iff]
    have hv1 : ‖v‖ ≤ 1 + ε_1 := by dsimp only [ε_punc] at hv; linarith
    linarith [hVsymm_norm v hv1]
  have hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc)) :=
    hq0_cd.comp V_δ.contDiff_invFun.contDiffOn (fun v hv => hVsymm_in_Uw v (mem_ball_zero_iff.mp hv))
  have hγ_sphere : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → ‖γ_punc v‖ = 1 :=
    fun v hv => hq0_norm _ (hVsymm_in_Uw v hv)
  have hγ_neck : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → |(γ_punc v) 2| < 1 / 2 :=
    fun v hv => hq0_neck _ (hVsymm_in_Uw v hv)
  have hγ_inj : Set.InjOn γ_punc (Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) := fun v₁ hv₁ v₂ hv₂ hEq =>
    V_δ.toEquiv.symm.injective (hq0_inj (hVsymm_in_Uw v₁ (by linarith [mem_closedBall_zero_iff.mp hv₁]))
      (hVsymm_in_Uw v₂ (by linarith [mem_closedBall_zero_iff.mp hv₂])) hEq)
  have hγ_imm : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → Function.Injective (fderiv ℝ γ_punc v) := fun v hv => by
    have hcomp : fderiv ℝ γ_punc v =
        (fderiv ℝ q_0 (V_δ.toEquiv.symm v)).comp (fderiv ℝ V_δ.toEquiv.symm v) :=
      fderiv_comp v ((hq0_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hVsymm_in_Uw v hv))).differentiableAt (by simp))
        (V_δ.contDiff_invFun.differentiable (by simp) v)
    rw [hcomp]
    have hV_inj : Function.Injective (fderiv ℝ V_δ.toEquiv.symm v) := by
      have h1 := fderiv_comp v (V_δ.contDiff_toFun.differentiable (by simp) (V_δ.toEquiv.symm v))
        (V_δ.contDiff_invFun.differentiable (by simp) v)
      have hright : (fun w => V_δ.toEquiv (V_δ.toEquiv.symm w)) = id := funext V_δ.toEquiv.right_inv
      rw [hright, fderiv_id] at h1
      intro a b hab
      have := congrArg (fderiv ℝ V_δ.toEquiv (V_δ.toEquiv.symm v)) hab
      simpa using (congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) h1).symm.trans
        (this.trans (congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) h1))
    exact (hq0_imm _ (hVsymm_in_Uw v hv)).comp hV_inj
  have hγ_core_eq : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1 + 2 * ε_punc),
      S_fin.core ⟨γ_punc v, mem_sphere_zero_iff_norm.mpr (hγ_sphere v (by linarith))⟩ =
        (F_base ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) := fun v hv => by
    have hv1 : ‖v‖ ≤ 1 + ε_1 := by dsimp only [ε_punc] at hv; linarith
    have hv32 : ‖v‖ ≤ 3 / 2 := by linarith
    have hEq_Fstr : (F_base ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) = F₀ (euc2ProdToEuc4 (a_δ v, v)) := by
      change F₀ (Φ_1.toEquiv (euc2ProdToEuc4 (x_hit.1, v))) = _; rw [hΦ1_at_xhit v hv32]
    rw [hEq_Fstr, hSfin_core, hq0_core _ (hVsymm_in_Uw v (by linarith))]
    change Ψ_ang (Ψ_δ (F₀ (euc2ProdToEuc4 (x₀.1, V_δ.toEquiv.symm v)))) = _
    rw [← hEq_push v hv1]
    have ha_A : a_δ v ∈ A_ret := hBox3_sub_A (by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith [(haδ_bd v).trans (min_le_left _ _)])
    exact hΨa_fix_avoid _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨euc2ProdToEuc4 (a_δ v, v), ⟨(a_δ v, v), ⟨ha_A, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩, rfl⟩)))))
  have hγ_core_in_cball : ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_punc →
      (F_base ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 3 := fun v hv => by
    rw [← hγ_core_eq v hv, hSfin_core,
      hDm_neck _ (hγ_neck v (by linarith)).le]
    exact Set.image_mono (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3))
      (hPush_b2 _ (v0ModelExactNeck_fst_snd (hγ_neck v (by linarith)).le).2.2.2.2.2)
  -- Verify `γ_punc 0 = swarmContractionHitPole.1` via uniqueness of `S_fin.core` hitting `(Qv.Q.S.whitney k).core`!
  have hγ_0 : γ_punc 0 = swarmContractionHitPole.1 := by
    let q_z : SphereS2 := ⟨γ_punc 0, mem_sphere_zero_iff_norm.mpr (hγ_sphere 0 (by rw [norm_zero]; linarith))⟩
    have hcore0 := hγ_core_eq 0 (by rw [norm_zero]; linarith)
    have hFstr0_W : (F_base ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, 0)) ∈ Set.range (Qv.Q.S.whitney k).core := by
      let u_z := euc4FstCLM (Φ_str.toEquiv (euc2ProdToEuc4 (x_hit.1, 0)))
      have hΦ_eq : Φ_str.toEquiv (euc2ProdToEuc4 (x_hit.1, 0)) = euc2ProdToEuc4 (u_z, 0) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ_str.toEquiv (euc2ProdToEuc4 (x_hit.1, 0)))]
        exact congrArg euc2ProdToEuc4 (Prod.ext rfl (by rw [hΦstr_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]))
      have hu_z_A : u_z ∈ A_ret :=
        (hΦ₀_pres_A _ 0).mpr ((hΦ1_pres_A x_hit.1 0).mpr (hBox3_sub_A (by
          rw [Metric.mem_closedBall, dist_eq_norm]; linarith)))
      refine ⟨⟨u_z, mem_closedBall_zero_iff.mpr hu_z_A.1⟩, ?_⟩
      change (Qv.Q.S.whitney k).core _ = F_base (Φ_str.toEquiv (euc2ProdToEuc4 (x_hit.1, 0)))
      rw [hΦ_eq]
      change _ = (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u_z, 0)))
      rw [preparedThinMap_product_eq_v3, smul_zero, (Qv.Q.S.whitney k).extMap_eq (⟨u_z, mem_closedBall_zero_iff.mpr hu_z_A.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)]
    have hqz_W : S_fin.core q_z ∈ Set.range (Qv.Q.S.whitney k).core := hcore0.symm ▸ hFstr0_W
    have hfix_W := hΨa_fix_avoid (S_fin.core q_z) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hqz_W))))))
    have hmid_W : Ψ_δ (D_m.sphere.core q_z) ∈ Set.range (Qv.Q.S.whitney k).core := by
      have hEq := Ψ_ang.toHomeomorph.injective ((hSfin_core q_z).symm.trans hfix_W.symm)
      rwa [hEq]
    have hqz_U : q_z ∈ U_pole := by
      by_contra hnot
      exact Set.disjoint_left.mp (hδuniq_ok δ hδ_pos.le hδ_le_uniq)
        ⟨D_m.sphere.core q_z, ⟨q_z, hnot, rfl⟩, (hΨ_δ _).symm⟩ hmid_W
    have hqz_neck : q_z ∈ swarmContractionNeck := hqz_U.1.le
    let w0 : Euc4 := swarmBlendNeckShifted (1 / 16) (q_z.1, 0)
    have hw0_b2 : w0 ∈ Metric.ball (0 : Euc4) 2 := (v0ModelExactNeck_fst_snd hqz_neck).2.2.2.2.2
    have hw0_4 : w0 ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hw0_b2)
    have hSy : Ψ_δ (D_m.sphere.core q_z) = C.scaledEmbed (v0Scale1 δ w0) := by
      rw [hDm_neck q_z hqz_neck, hΨ_δ, s31cLocalChartPush_scaledEmbed C hR4 χ δ hw0_4,
        s31cLocalScale1_eq_v0Scale1_of_one δ (hχ_one w0 (Or.inl ⟨q_z, hqz_neck, rfl⟩)) (mem_ball_zero_iff.mp hw0_b2).le]
    have hrho_sc : cliffRhoSq (v0Scale1 δ w0) ≤ cliffR0 ^ 2 := by
      have hw0_rho : cliffRhoSq w0 < (cliffR0 / 2) ^ 2 := hqz_U.2
      have hw0_n1_le : ‖euc4FstCLM w0‖ ≤ 1 := by rw [(v0ModelExactNeck_fst_snd hqz_neck).2.1]; exact (swarmR1_bounds _).2
      have hf_n : ‖euc4FstCLM (v0Scale1 δ w0)‖ = (1 - δ) * ‖euc4FstCLM w0‖ := by
        rw [v0Scale1_fst_of_le2 δ (mem_ball_zero_iff.mp hw0_b2).le, norm_smul, Real.norm_of_nonneg (by linarith)]
      have h1_diff : |1 - ‖euc4FstCLM w0‖| ≤ cliffR0 / 2 := by
        have hsq : (1 - ‖euc4FstCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by unfold cliffRhoSq at hw0_rho; nlinarith [sq_nonneg (1 - ‖euc4SndCLM w0‖)]
        rw [← sq_abs] at hsq; nlinarith [abs_nonneg (1 - ‖euc4FstCLM w0‖), cliffR0_pos]
      have h2_diff : (1 - ‖euc4SndCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by
        unfold cliffRhoSq at hw0_rho; nlinarith [sq_nonneg (1 - ‖euc4FstCLM w0‖)]
      have h1_sc : |1 - ‖euc4FstCLM (v0Scale1 δ w0)‖| ≤ 3 * cliffR0 / 4 := by
        rw [hf_n, show 1 - (1 - δ) * ‖euc4FstCLM w0‖ = (1 - ‖euc4FstCLM w0‖) + δ * ‖euc4FstCLM w0‖ by ring]
        have hle_d : δ * ‖euc4FstCLM w0‖ ≤ cliffR0 / 4 := by nlinarith [norm_nonneg (euc4FstCLM w0)]
        rw [abs_le] at h1_diff ⊢; constructor <;> linarith [mul_nonneg hδ_pos.le (norm_nonneg (euc4FstCLM w0))]
      unfold cliffRhoSq; rw [v0Scale1_snd]
      have h1sq : (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖) ^ 2 ≤ (3 * cliffR0 / 4) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖), cliffR0_pos]
      nlinarith [cliffR0_pos]
    have hmem_car : Ψ_δ (D_m.sphere.core q_z) ∈ Qv.swarmClosedTorusCarrier k := by
      rw [hSy]; rcases cliffRhoSq_le_mem_stage_union_puncture hrho_sc with hD | ⟨p, hp⟩
      · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hD, rfl⟩
      · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq k p, hp]
    obtain ⟨w', ⟨hw'Q, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model k ⟨hmid_W, hmem_car⟩
    have hsc_w' : v0Scale1 δ w0 = w' := C.scaledEmbed_injOn hR4.le
      (by rw [mem_closedBall_zero_iff]; exact ((v0Scale1_norm_le hδ_pos.le hδ1.le _).trans (mem_ball_zero_iff.mp hw0_b2).le).trans (by norm_num))
      hw'4 (hSy.symm.trans hw'Eq.symm)
    have hw0_Q : w0 ∈ DiffTop.ModelWhitneyQuarter :=
      (v0Scale1_mem_modelWhitneyQuarter_iff hδ_pos hδ1 (mem_ball_zero_iff.mp hw0_b2).le).mp (hsc_w'.symm ▸ hw'Q)
    exact congrArg Subtype.val ((swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16) hqz_neck).mp hw0_Q)
  -- Exact graph characterization `hRet_graph_iff`!
  have hRet_graph_iff : ∀ (q : SphereS2) (u v : Euc 2),
      ‖u‖ ≤ 1 → (∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖) →
      ‖v‖ ≤ 1 + 2 * ε_punc →
      S_fin.core q = (F_base ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (u, v)) →
        u = x_hit.1 ∧ q.1 = γ_punc v := fun q u v hu1 hup hv hEq => by
    have hv1 : ‖v‖ ≤ 1 + ε_1 := by dsimp only [ε_punc] at hv; linarith
    have hv32 : ‖v‖ ≤ 3 / 2 := by linarith
    let u' := euc4FstCLM (Φ_1.toEquiv (euc2ProdToEuc4 (u, v)))
    have hΦ1_eq : Φ_1.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u', v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ_1.toEquiv (euc2ProdToEuc4 (u, v)))]
      exact congrArg euc2ProdToEuc4 (Prod.ext rfl (by rw [hΦ1_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]))
    have hu'_A : u' ∈ A_ret := (hΦ1_pres_A u v).mpr ⟨hu1, hup⟩
    have hF0_eq : S_fin.core q = F₀ (euc2ProdToEuc4 (u', v)) := by
      rw [hEq]; change F₀ (Φ_1.toEquiv (euc2ProdToEuc4 (u, v))) = _; rw [hΦ1_eq]
    have hmem_Kbs : F₀ (euc2ProdToEuc4 (u', v)) ∈ K_base_slab :=
      ⟨euc2ProdToEuc4 (u', v), ⟨(u', v), ⟨hu'_A, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩, rfl⟩
    have hfix_Kbs := hΨa_fix_avoid _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem_Kbs)))))
    have hmid_eq : Ψ_δ (D_m.sphere.core q) = F₀ (euc2ProdToEuc4 (u', v)) :=
      Ψ_ang.toHomeomorph.injective ((hSfin_core q).symm.trans (hF0_eq.trans hfix_Kbs.symm))
    -- `q` must lie in `swarmContractionNeck` (since `Ψ_δ '' K_sheets` avoids `K_base_slab`)!
    have hq_neck : q ∈ swarmContractionNeck := by
      rcases hSphere_cases q with hlt | ⟨s, u_c, rfl⟩
      · exact hlt.le
      · exfalso
        have hsh : D_m.sphere.core (swarmContractionCapParam s u_c) ∈ K_sheets := by
          rw [hDm_cap s u_c]; exact Set.mem_iUnion.mpr ⟨s, u_c, rfl⟩
        exact Set.disjoint_left.mp (hδshB_ok δ hδ_pos.le hδ_le_shB)
          ⟨D_m.sphere.core (swarmContractionCapParam s u_c), hsh, (hΨ_δ _).symm.trans hmid_eq⟩ hmem_Kbs
    have hF0_in_push : F₀ (euc2ProdToEuc4 (u', v)) ∈ Ψ_δ '' SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k :=
      ⟨D_m.sphere.core q, Or.inl ⟨q, hq_neck, (hDm_neck q hq_neck).symm⟩, hmid_eq⟩
    have hu'_eq : u' = a_δ v := (hGraph_δ u' hu'_A v hv1).mp hF0_in_push
    have hu_eq : u = x_hit.1 := by
      have h1 : Φ_1.toEquiv (euc2ProdToEuc4 (u, v)) = Φ_1.toEquiv (euc2ProdToEuc4 (x_hit.1, v)) := by
        rw [hΦ1_eq, hu'_eq, hΦ1_at_xhit v hv32]
      have hinj := Φ_1.toEquiv.injective h1
      simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM hinj
    refine ⟨hu_eq, ?_⟩
    have hq_eq : D_m.sphere.core q =
        D_m.sphere.core ⟨γ_punc v, mem_sphere_zero_iff_norm.mpr (hγ_sphere v (by linarith))⟩ := by
      rw [hq0_core _ (hVsymm_in_Uw v (by linarith))]
      exact Ψ_δ.toHomeomorph.injective (hmid_eq.trans (by rw [hu'_eq, hEq_push v hv1]))
    exact congrArg Subtype.val (hDm_neck_inj hq_neck (hγ_neck v (by linarith)).le hq_eq)
  exact ⟨{
    Th := Th
    S_fin := S_fin
    hReg := hSfin_reg
    hFinDP := hSfin_finDP
    r₀ := r₀
    hr₀_pos := hr₀0
    hr₀_lt := hr₀_lt14
    hr₀_le := hr₀_le_cap
    o_s := o_s
    ho_pos := fun s => by rw [ho_norm]; exact hρhalf_pos
    ho_lt := ho_lt_Th
    hDP_in_sheets := hSfin_dp_sheets
    hSheet_core_eq := hSheet_core_eq
    hSheet_hits_only := hSheet_hits_only
    hFraming_sub := hSfin_fr_sub.trans (Set.diff_subset.trans hUstar_sub)
    hFraming_disj_body := Set.disjoint_left.mpr fun _ hx hb =>
      (hSfin_fr_sub hx).2 (Or.inr (Or.inr (Or.inr hb)))
    hFraming_disj_foreignStage1 := fun l hlk => Set.disjoint_left.mpr fun x hx hl => by
      rw [S1.stage1_thickening_eq l] at hl
      rcases hl with hret | htor
      · exact (hSfin_fr_sub hx).2 (Or.inr (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, hret⟩)))))
      · exact (hSfin_fr_sub hx).2 (Or.inr (Or.inl (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨l, htor⟩)))))
    hFraming_disj_ownTori := fun j => Set.disjoint_left.mpr fun _ hx hj =>
      (hSfin_fr_sub hx).2 (Or.inr (Or.inl (Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨k, j, hj⟩)))))
    hFraming_disj_localFill := fun l j hnot => Set.disjoint_left.mpr fun _ hx hlf =>
      (hSfin_fr_sub hx).2 (Or.inr (Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨⟨l, j⟩, hnot⟩, hlf⟩)))))
    hFraming_disj_localFillGrope := Set.disjoint_left.mpr fun _ hx hgr =>
      (hSfin_fr_sub hx).2 (Or.inr (Or.inr (Or.inl (Or.inl (s31c_localFillGrope_sub_allLocalFillClosed S1 hgr)))))
    hFraming_disj_collar := fun l => Set.disjoint_left.mpr fun _ hx hc =>
      (hSfin_fr_sub hx).2 (Or.inr (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hc⟩)))))
    hCore_clear_capBdy := fun m => hSfin_disj_Zns.mono_right (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨m, hy⟩))
    hCore_clear_neckSlab := fun m => by
      by_cases hmk : m = k
      · subst m; exact hSfin_disj_Zns.mono_right Set.subset_union_left
      · exact (Set.disjoint_left.mpr fun _ hx hns =>
          (hSfin_fr_sub (S_fin.range_core_subset hx)).2
            (Or.inr (Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, hns⟩))))))
    x_hit := x_hit
    hx_inner := hx_hit_inner
    hx_ret := hx_hit_ret
    Φ_str := Φ_str
    hΦ_snd := hΦstr_snd
    r_str_box := r_str_box
    hr_str_pos := by dsimp only [r_str_box]; linarith
    hΦ_fix_out := hΦstr_fix_out
    hBox_ret := hBox_ret
    ε_punc := ε_punc
    hε_pos := hεpunc_pos
    hε_lt := hεpunc_lt
    U_ret := U_ret
    hUret_open := hUret_open
    hUret_sub := hUret_sub
    hFstr_cd := hFstr_cd
    hFstr_bij := hFstr_bij
    hFstr_inj := hFstr_inj
    γ_punc := γ_punc
    hγ_cd := hγ_cd
    hγ_sphere := hγ_sphere
    hγ_0 := hγ_0
    hγ_neck := hγ_neck
    hγ_inj := hγ_inj
    hγ_imm := hγ_imm
    hγ_core_eq := hγ_core_eq
    hγ_core_in_cball := hγ_core_in_cball
    hRet_graph_iff := hRet_graph_iff
  }⟩

end RawDualSphereBuilder

#print axioms Poincare4DModern.Core.s31c_exists_smooth_neck_preimage
#print axioms Poincare4DModern.Core.s31cAllLocalFillClosed_isClosed
#print axioms Poincare4DModern.Core.s31c_localFillGrope_sub_allLocalFillClosed
#print axioms Poincare4DModern.Core.s31c_isClosed_allStage1Tori
#print axioms Poincare4DModern.Core.s31c_exists_sub25_rawDualSphere_one

end Poincare4DModern.Core
