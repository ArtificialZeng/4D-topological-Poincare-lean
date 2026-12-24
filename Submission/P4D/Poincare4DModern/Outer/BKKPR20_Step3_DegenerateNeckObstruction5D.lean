import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalStep3Bridge5D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-- A smooth injective normal reparametrization whose differential vanishes at
the zero section. -/
def degenerateNormalCube (v : Euc 2) : Euc 2 := ‖v‖ ^ 2 • v

lemma degenerateNormalCube_norm (v : Euc 2) : ‖degenerateNormalCube v‖ = ‖v‖ ^ 3 := by
  rw [degenerateNormalCube, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  ring

lemma degenerateNormalCube_zero : degenerateNormalCube 0 = 0 := by simp [degenerateNormalCube]

lemma contDiff_degenerateNormalCube : ContDiff ℝ ∞ degenerateNormalCube :=
  (contDiff_norm_sq ℝ).smul contDiff_id

lemma injective_degenerateNormalCube : Function.Injective degenerateNormalCube := by
  intro v w h
  have hn3 : ‖v‖ ^ 3 = ‖w‖ ^ 3 := by
    simpa only [degenerateNormalCube_norm] using congrArg norm h
  have hn := (pow_left_inj₀ (norm_nonneg v) (norm_nonneg w) (by decide : (3 : ℕ) ≠ 0)).mp hn3
  by_cases hv : v = 0
  · subst v
    exact (norm_eq_zero.mp (hn.symm.trans norm_zero)).symm
  · apply smul_right_injective (Euc 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
    simpa only [degenerateNormalCube, ← hn] using h

lemma degenerateNormalCube_mem (v : ClosedD2) : degenerateNormalCube v.1 ∈ ClosedD2 := by
  rw [mem_closedBall_zero_iff, degenerateNormalCube_norm]
  exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp v.2)

lemma degenerateNormalCube_line (u : Euc 2) (hu : ‖u‖ = 1) (t : ℝ) :
    degenerateNormalCube (t • u) = t ^ 3 • u := by
  rw [degenerateNormalCube, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, smul_smul]
  congr 1

private def neckObstructionEuc2ProdToEuc4CLM : (Euc 2 × Euc 2) →L[ℝ] Euc4 where
  toFun := euc2ProdToEuc4
  map_add' x y := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3]
  map_smul' r x := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3]
  cont := continuous_euc2ProdToEuc4

section AnnularSphere

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- The annular type accepts a singular but locally injective normal reparametrization. -/
def AnnularCInfFramedSphere.degenerateNormalFraming (g : AnnularCInfFramedSphere M K) :
    AnnularCInfFramedSphere M K :=
  let f : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 :=
    fun p => (p.1, ⟨degenerateNormalCube p.2.1, degenerateNormalCube_mem p.2⟩)
  have hf : Continuous f := continuous_fst.prodMk
    ((contDiff_degenerateNormalCube.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hi : Function.Injective f := by
    intro a b h
    have h1 := congrArg (fun q : SphereS2 × ClosedD2 => q.1) h
    have h2 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h
    exact Prod.ext h1 (Subtype.ext (injective_degenerateNormalCube h2))
  { framing := ⟨fun p => g.framing (f p), g.framing.continuous.comp hf⟩
    disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨f p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨V, hV, hVi⟩ := g.locally_injective (f p)
      exact ⟨f ⁻¹' V, hf.continuousAt.preimage_mem_nhds hV,
        fun a ha b hb h => hi (hVi ha hb h)⟩
    extMap := fun p => g.extMap (p.1, degenerateNormalCube p.2)
    contMDiffOn_extMap := g.contMDiffOn_extMap.comp
      (contDiff_fst.prodMk (contDiff_degenerateNormalCube.comp contDiff_snd)).contMDiff.contMDiffOn
      (fun _ hp => ⟨hp.1, trivial⟩)
    extMap_eq := fun w v => g.extMap_eq w ⟨degenerateNormalCube v.1, degenerateNormalCube_mem v⟩ }

lemma AnnularCInfFramedSphere.degenerateNormalFraming_extMap
    (g : AnnularCInfFramedSphere M K) (p : Euc 3 × Euc 2) :
    g.degenerateNormalFraming.extMap p = g.extMap (p.1, degenerateNormalCube p.2) := rfl

lemma AnnularCInfFramedSphere.degenerateNormalFraming_core
    (g : AnnularCInfFramedSphere M K) :
    g.degenerateNormalFraming.core = g.core := by
  apply ContinuousMap.ext
  intro w
  change g.framing (w, ⟨degenerateNormalCube 0, _⟩) = g.framing (w, ⟨0, _⟩)
  congr 2
  apply Subtype.ext
  exact degenerateNormalCube_zero

lemma AnnularCInfFramedSphere.degenerateNormalFraming_coreMap
    (g : AnnularCInfFramedSphere M K) (θ : SphereS2) :
    annularSphereLocalCoreMap4D g.degenerateNormalFraming θ = annularSphereLocalCoreMap4D g θ := by
  funext u
  change g.extMap (sphereLocalParam4D θ u, degenerateNormalCube 0) =
    g.extMap (sphereLocalParam4D θ u, 0)
  rw [degenerateNormalCube_zero]

lemma AnnularCInfFramedSphere.degenerateNormalFraming_range
    (g : AnnularCInfFramedSphere M K) :
    Set.range g.degenerateNormalFraming.framing ⊆ Set.range g.framing := by
  rintro _ ⟨⟨w, v⟩, rfl⟩
  exact ⟨(w, ⟨degenerateNormalCube v.1, degenerateNormalCube_mem v⟩), rfl⟩

/-- A degenerate normal reparametrization forbids the bijective derivative of
the northern neck prescribed by the universal builder. -/
theorem no_annularNeckData_of_degenerateNormalFraming
    (g G : AnnularCInfFramedSphere M K)
    (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1) :
    ¬ Nonempty (DoubleTubedAnnularNeckData g.degenerateNormalFraming G v₁ v₂ r₀ hr₀ hb₁ hb₂) := by
  rintro ⟨N⟩
  let w : SphereS2 := ⟨WithLp.toLp 2 ![(12 / 13 : ℝ), 0, 5 / 13], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    ⟩
  have hw : w.1 2 = (5 / 13 : ℝ) := rfl
  let v : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D w, 0)
  let m : M := N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (w.1, 0))
  let e := chartAt Euc4 m
  let F : Euc4 → Euc4 := e ∘ fun z => N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁
    (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  have hbij : Function.Bijective (fderiv ℝ F z₀) :=
    N.neck₁_bij (w, v) (by change |w.1 2 - 1 / 2| ≤ (1 / 8 : ℝ); rw [hw]; norm_num)
  let u : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.single]
  have hun : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  let d : Euc4 := euc2ProdToEuc4 (0, u)
  have hd : d ≠ 0 := by
    intro h
    have h' : d = euc2ProdToEuc4 (0, (0 : Euc 2)) := by
      rw [h]
      ext i
      fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3]
    have h'' := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) h'
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, u))).2 =
      (euc4ToEuc2Prod (euc2ProdToEuc4 (0, (0 : Euc 2)))).2 at h''
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at h''
    exact hun h''
  have hF : DifferentiableAt ℝ F z₀ := by
    by_contra h
    have hz := fderiv_zero_of_not_differentiableAt h
    apply hd
    apply hbij.1
    simp [hz]
  let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (sphereLocalCoord4D w, t • u)
  have hγ₀ : γ 0 = z₀ := by simp [γ, z₀]
  have hγ : HasDerivAt γ d 0 := by
    have hs : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    exact neckObstructionEuc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (sphereLocalCoord4D w)).prodMk hs)
  have hleft : HasDerivAt (F ∘ γ) (fderiv ℝ F z₀ d) 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F z₀) (γ 0) := by rw [hγ₀]; exact hF.hasFDerivAt
    exact hF'.comp_hasDerivAt (0 : ℝ) hγ
  let a : Euc 3 := doubleBeltMid w.1
  have haS : a ∈ SphereS2 := doubleBeltMid_mem_sphere (by rw [hw]; norm_num)
  have haD : (a, (0 : Euc 2)) ∈ annularSphereDomain :=
    mem_annularSphereDomain_of_sphere ⟨a, haS⟩ 0
  have hm : g.extMap (a, 0) = m := by
    have h := N.agree_north_bot (w.1, (0 : Euc 2)) w.2
      (by change 5 / 16 < w.1 2; rw [hw]; norm_num)
      (by change w.1 2 < 7 / 16; rw [hw]; norm_num)
    rw [AnnularCInfFramedSphere.degenerateNormalFraming_extMap, degenerateNormalCube_zero] at h
    exact h
  let J : Euc 3 × Euc 2 → Euc4 := e ∘ g.extMap
  have hJ : DifferentiableAt ℝ J (a, 0) := by
    have he_atlas : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas _
    have he_src : g.extMap (a, 0) ∈ e.source := by
      rw [hm]
      exact mem_chart_source Euc4 m
    exact (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he_atlas he_src).comp _
      (g.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds haD)))).differentiableAt (by simp)
  let η : ℝ → Euc 3 × Euc 2 := fun t => (a, t ^ 3 • u)
  have hη0 : η 0 = (a, 0) := by simp [η]
  have hη : HasDerivAt η 0 0 := by
    have hs : HasDerivAt (fun t : ℝ => t ^ 3 • u) 0 0 := by
      simpa using (hasDerivAt_pow 3 (0 : ℝ)).smul_const u
    exact (hasDerivAt_const (0 : ℝ) a).prodMk hs
  have hright : HasDerivAt (J ∘ η) 0 0 := by
    have hJ' : HasFDerivAt J (fderiv ℝ J (a, 0)) (η 0) := by rw [hη0]; exact hJ.hasFDerivAt
    simpa using hJ'.comp_hasDerivAt (0 : ℝ) hη
  have hcurves : F ∘ γ = J ∘ η := by
    funext t
    dsimp [F, γ, J, η]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
    have h := N.agree_north_bot (w.1, t • u) w.2
      (by change 5 / 16 < w.1 2; rw [hw]; norm_num)
      (by change w.1 2 < 7 / 16; rw [hw]; norm_num)
    rw [AnnularCInfFramedSphere.degenerateNormalFraming_extMap, degenerateNormalCube_line u hu t] at h
    exact congrArg e h.symm
  have hz : fderiv ℝ F z₀ d = 0 := hleft.unique (hcurves.symm ▸ hright)
  apply hd
  apply hbij.1
  rw [hz, map_zero]

end AnnularSphere


/-- The original universal neck-builder clause of the frozen Step 3 obligation,
without additional regularity hypotheses. -/
def Step3FrozenNeckBuilder5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ) : Prop :=
  Nonempty (∀ (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
      (L : χ → AnnularCInfFramedSphere M ∅),
      (∀ (k : χ) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 63 / 64 → (discCInf k).core u ∉ S_big.ObsAll) →
      (∀ k : χ, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar) →
      (∀ (k : χ) (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 → (L k).framing (w, v) ∉ C.K_W) →
      (∀ (k l : χ), Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map)) →
      Pairwise (Disjoint on fun k : χ => Set.range (L k).framing) →
      (∀ k : χ, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
        |w₀.1 2| < 3 / 4 ∧
        (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
        manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
          (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0) →
      (∀ k₁ k₂ : χ, k₁ ≠ k₂ → Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core)) →
      DoubleTubedCliffordNeckFamily orient C discCInf L)

/-- If the frozen universal neck builder and even one admissible family of
input discs and spheres exist, the excess-pair type is empty. -/
theorem isEmpty_of_frozenNeckBuilder_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hBuilder : Step3FrozenNeckBuilder5D orient C S_big)
    (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
    (L : χ → AnnularCInfFramedSphere M ∅)
    (hdisc_avoid_big : ∀ (k : χ) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 63 / 64 →
      (discCInf k).core u ∉ S_big.ObsAll)
    (hL_sub_big : ∀ k : χ, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar)
    (hL_mid_KW : ∀ (k : χ) (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 →
      (L k).framing (w, v) ∉ C.K_W)
    (hL_disj_bdy : ∀ (k l : χ), Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map))
    (hL_pw : Pairwise (Disjoint on fun k : χ => Set.range (L k).framing))
    (hL_disc_diag : ∀ k : χ, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
      |w₀.1 2| < 3 / 4 ∧
      (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
        (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0)
    (hL_disc_off : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core)) :
    IsEmpty χ := by
  obtain ⟨buildNecks⟩ := hBuilder
  let L' : χ → AnnularCInfFramedSphere M ∅ := fun k => (L k).degenerateNormalFraming
  have hsub (k : χ) : Set.range (L' k).framing ⊆ Set.range (L k).framing :=
    (L k).degenerateNormalFraming_range
  have hcore (k : χ) : (L' k).core = (L k).core := (L k).degenerateNormalFraming_core
  have hcoreMap (k : χ) (w : SphereS2) :
      annularSphereLocalCoreMap4D (L' k) w = annularSphereLocalCoreMap4D (L k) w :=
    (L k).degenerateNormalFraming_coreMap w
  have hL'_mid_KW (k : χ) (w : SphereS2) (v : ClosedD2) (hw : |w.1 2| ≤ 7 / 8) :
      (L' k).framing (w, v) ∉ C.K_W := by
    change (L k).framing (w, ⟨degenerateNormalCube v.1, degenerateNormalCube_mem v⟩) ∉ C.K_W
    exact hL_mid_KW k w _ hw
  have hL'_disc_diag : ∀ k : χ, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
      |w₀.1 2| < 3 / 4 ∧
      (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L' k).core w ↔ u = u₀ ∧ w = w₀) ∧
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
        (annularSphereLocalCoreMap4D (L' k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0 := by
    intro k
    simpa only [hcore k, hcoreMap k] using hL_disc_diag k
  have hL'_disc_off : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (discCInf k₁).core) (Set.range (L' k₂).core) := by
    intro k₁ k₂ hne
    simpa only [hcore k₂] using hL_disc_off k₁ k₂ hne
  let F := buildNecks discCInf L' hdisc_avoid_big
    (fun k => (hsub k).trans (hL_sub_big k)) hL'_mid_KW
    (fun k l => (hL_disj_bdy k l).mono_left (hsub k))
    (fun k l hne => (hL_pw hne).mono (hsub k) (hsub l))
    hL'_disc_diag hL'_disc_off
  refine ⟨fun k => ?_⟩
  exact no_annularNeckData_of_degenerateNormalFraming (L k) ((F.G k).weaken_K)
    (F.v₁ k) (F.v₂ k) (F.r₀ k) (F.hr₀ k) (F.hb₁ k) (F.hb₂ k) ⟨F.N k⟩

#print axioms isEmpty_of_frozenNeckBuilder_4d

#print axioms no_annularNeckData_of_degenerateNormalFraming
#print axioms AnnularCInfFramedSphere.degenerateNormalFraming_core
#print axioms AnnularCInfFramedSphere.degenerateNormalFraming_coreMap
#print axioms AnnularCInfFramedSphere.degenerateNormalFraming_range

end Poincare4DModern.Outer
