import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_AnnularGuidedStrips5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The normalized thin collar of the actual compact Whitney circle formed
by the two finite-incident spherical strips. The chart identifies the two
incident original sheets in open parametrizations (not abstract sheets). -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

section
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ_in : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ_in}
  {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {orient : SmoothOrientation4D M}
  (A : BKKPR20Step2Data5D hU Wctrl orient)
  (G : Step3GeometricDualPackage_A7 A.belt A.att)
  (θ_S θ_T : A.ι → SphereS2)
  {χ : Type} {pairX : χ → A.ι} {pairY : χ → A.κ}
  {x y : χ → Bool → SphereS2}
  (X : Step3SphereArcStrips5D pairX x (step3BeltBad A G θ_S))
  (Y : Step3SphereArcStrips5D pairY y (step3AttBad A G θ_T))
  (k : χ)

theorem thinCollarForPhysicalCircle
    (hit : ∀ d, (A.belt (pairX k)).core (x k d) = (A.att (pairY k)).core (y k d))
    (signed : ∀ d, manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (A.belt (pairX k)) (x k d))
      (annularSphereLocalCoreMap4D (A.att (pairY k)) (y k d))
      (sphereLocalCoord4D (x k d)) (sphereLocalCoord4D (y k d)) = signToInt d)
    {V : Set M} (hV : IsOpen V)
    (hKsub : step3PhysicalCircle A G θ_S θ_T X Y k ⊆ V)
    (hcross : ∀ s t, s ∈ Set.Icc (-1 : ℝ) 1 → t ∈ Set.Icc (-1 : ℝ) 1 →
      step3BeltArcPt A G θ_S X k s = step3AttArcPt A G θ_T Y k t →
      (s = -1 ∧ t = -1) ∨ (s = 1 ∧ t = 1))
    (hK_B : step3PhysicalCircle A G θ_S θ_T X Y k ∩ Set.range (A.belt (pairX k)).core ⊆
      step3BeltArcPt A G θ_S X k '' Set.Icc (-1 : ℝ) 1)
    (hK_T : step3PhysicalCircle A G θ_S θ_T X Y k ∩ Set.range (A.att (pairY k)).core ⊆
      step3AttArcPt A G θ_T Y k '' Set.Icc (-1 : ℝ) 1) :
    let B := Set.range (A.belt (pairX k)).core
    let T := Set.range (A.att (pairY k)).core
    let K := step3PhysicalCircle A G θ_S θ_T X Y k
    ∃ (a b : Euc 2 → M) (ha : Set.range a ⊆ B) (hb : Set.range b ⊆ T)
      (ρ : ℝ) (Φ : Euc4 → M),
      Topology.IsOpenEmbedding (fun u => (⟨a u,ha ⟨u,rfl⟩⟩ : B)) ∧
      Topology.IsOpenEmbedding (fun u => (⟨b u,hb ⟨u,rfl⟩⟩ : T)) ∧
      0 < ρ ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ
        (Metric.thickening ρ parabLensBdry4D) ∧
      Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      Φ '' Metric.thickening ρ parabLensBdry4D ⊆ V ∧
      (∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = a (WithLp.toLp 2 ![s,t])) ∧
      (∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = b (WithLp.toLp 2 ![t,s])) ∧
      Φ '' parabLensBdry4D = K ∧
      (∀ z ∈ parabLensBdry4D, Φ z ∈ B →
        ∃ s : ℝ, |s| ≤ 1 ∧ Φ z = a (WithLp.toLp 2 ![s,(0:ℝ)])) ∧
      (∀ z ∈ parabLensBdry4D, Φ z ∈ T →
        ∃ s : ℝ, |s| ≤ 1 ∧ Φ z = b (WithLp.toLp 2 ![(0:ℝ),s])) := by
  classical
  intro B T K
  let F_bot := A.belt (pairX k)
  let G_top := A.att (pairY k)
  let aX := step3BeltArcPt A G θ_S X k
  let aY := step3AttArcPt A G θ_T Y k
  let φ_F := stripChartDiffeo_S3 (X.radius (pairX k)) (X.radius_pos (pairX k)) (X.map (pairX k)) (X.height k) false
  let φ_G := stripChartDiffeo_S3 (Y.radius (pairY k)) (Y.radius_pos (pairY k)) (Y.map (pairY k)) (Y.height k) true
  have hF_arc (s : ℝ) : (⟨sphereReflectTo (X.north (pairX k))
      (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![s,(0:ℝ)]))),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = X.arcPt k s := by
    apply Subtype.ext
    simp [φ_F,stripChartDiffeo_S3,stage3ArcAffine,Step3SphereArcStrips5D.arcPt,Step3SphereArcStrips5D.chartParam]
  have hG_arc (s : ℝ) : (⟨sphereReflectTo (Y.north (pairY k))
      (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0:ℝ),s]))),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = Y.arcPt k s := by
    apply Subtype.ext
    simp [φ_G,stripChartDiffeo_S3,stage3ArcAffine,Step3SphereArcStrips5D.arcPt,Step3SphereArcStrips5D.chartParam]
  have hx (d : Bool) : sphereReflectTo (X.north (pairX k))
      (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![(if d then 1 else -1 : ℝ),0]))) =
      (x k d).1 := by
    exact congrArg Subtype.val ((hF_arc _).trans (X.arcPt_endpoint k d))
  have hy (d : Bool) : sphereReflectTo (Y.north (pairY k))
      (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![0,(if d then 1 else -1 : ℝ)]))) =
      (y k d).1 := by
    exact congrArg Subtype.val ((hG_arc _).trans (Y.arcPt_endpoint k d))
  have hY_int (s : ℝ) (hs1 : -1 < s) (hs2 : s < 1) : aY s ∉ Set.range F_bot.core := by
    intro hmem
    obtain ⟨t,ht,he⟩ := hK_B ⟨Or.inr ⟨s,⟨hs1.le,hs2.le⟩,rfl⟩,hmem⟩
    rcases hcross t s ht ⟨hs1.le,hs2.le⟩ he with h | h
    · linarith [h.2]
    · linarith [h.2]
  obtain ⟨flip,ρ,Φ,hρ,hρlim,hsm,hinj,hbij,hsub,hF,hG⟩ :=
    exists_step3_thinCollar_on_annular_strips_4d orient hV F_bot G_top
      (A.hbelt_inj (pairX k)) (A.hbelt_bij (pairX k)) (A.hatt_inj (pairY k)) (A.hatt_bij (pairY k))
      (X.north (pairX k)) (X.radius_pos (pairX k)) (X.map (pairX k)) (X.map_cd (pairX k)) (X.map_inv_cd (pairX k)) (X.height k)
      (Y.north (pairY k)) (Y.radius_pos (pairY k)) (Y.map (pairY k)) (Y.map_cd (pairY k)) (Y.map_inv_cd (pairY k)) (Y.height k)
      (δ_lim := 1) zero_lt_one
      (x k true) (x k false) (y k true) (y k false)
      (hx true) (hx false) (hy true) (hy false) (hit true) (hit false)
      (by simpa [signToInt] using signed true) (by simpa [signToInt] using signed false)
      (fun s hs1 hs2 => by rw [hG_arc s]; exact hY_int s hs1 hs2)
      (fun s hs => by rw [hF_arc s]; exact hKsub (Or.inl ⟨s,hs,rfl⟩))
      (fun s hs => by rw [hG_arc s]; exact hKsub (Or.inr ⟨s,hs,rfl⟩))
  let a : Euc 2 → M := fun u => F_bot.extMap
    (sphereReflectTo (X.north (pairX k)) (sphereS2HemispherePlus (φ_F (flipEuc2 flip u))),0)
  let b : Euc 2 → M := fun u => G_top.extMap
    (sphereReflectTo (Y.north (pairY k)) (sphereS2HemispherePlus (φ_G u)),0)
  obtain ⟨ha,hAopen⟩ := annularSphere_strip_openEmbedding_S3 F_bot (A.hbelt_inj (pairX k))
      (X.north (pairX k)) φ_F flip
  obtain ⟨hb,hBopen⟩ := annularSphere_strip_openEmbedding_S3 G_top (A.hatt_inj (pairY k))
      (Y.north (pairY k)) φ_G false
  have hb0 (u : Euc 2) : flipEuc2 false u = u := by ext i; fin_cases i <;> simp [flipEuc2]
  have ha0 (s : ℝ) : flipEuc2 flip (WithLp.toLp 2 ![s,(0:ℝ)]) = WithLp.toLp 2 ![s,(0:ℝ)] := by
    cases flip <;> ext i <;> fin_cases i <;> simp [flipEuc2]
  have ha_arc (s : ℝ) : a (WithLp.toLp 2 ![s,(0:ℝ)]) = aX s := by
    unfold a
    rw [ha0]
    change _ = F_bot.core (X.arcPt k s)
    rw [← hF_arc s]
    exact F_bot.extMap_eq ⟨sphereReflectTo (X.north (pairX k))
      (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![s,(0:ℝ)]))),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ ⟨0,mem_closedBall_self zero_le_one⟩
  have hb_arc (s : ℝ) : b (WithLp.toLp 2 ![(0:ℝ),s]) = aY s := by
    change _ = G_top.core (Y.arcPt k s)
    rw [← hG_arc s]
    exact G_top.extMap_eq ⟨sphereReflectTo (Y.north (pairY k))
      (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0:ℝ),s]))),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ ⟨0,mem_closedBall_self zero_le_one⟩
  have ha_sub : Set.range a ⊆ B := by
    rintro _ ⟨u,rfl⟩
    exact ha u
  have hb_sub : Set.range b ⊆ T := by
    rintro _ ⟨u,rfl⟩
    simpa only [hb0] using hb u
  have hAopen' : Topology.IsOpenEmbedding (fun u => (⟨a u,ha_sub ⟨u,rfl⟩⟩ : B)) := hAopen
  have hBopen' : Topology.IsOpenEmbedding (fun u => (⟨b u,hb_sub ⟨u,rfl⟩⟩ : T)) := by
    simpa only [hb0] using hBopen
  have hF' : ∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = a (WithLp.toLp 2 ![s,t]) := hF
  have hG' : ∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = b (WithLp.toLp 2 ![t,s]) := hG
  have hF_bd (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
      Φ (parabSheetF (WithLp.toLp 2 ![s,(0:ℝ)])) = aX s := by
    rw [hF' s 0 (by rw [abs_le]; constructor <;> linarith [hs.1,hs.2])
      (by rw [abs_zero]; positivity),ha_arc]
  have hG_bd (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
      Φ (parabSheetG (WithLp.toLp 2 ![(0:ℝ),s])) = aY s := by
    rw [hG' 0 s (by rw [abs_le]; constructor <;> linarith [hs.1,hs.2])
      (by rw [abs_zero]; positivity),hb_arc]
  have hbdry_eq : Φ '' parabLensBdry4D = K := by
    ext m; constructor
    · rintro ⟨z,⟨h0,h3,h1,h2⟩,rfl⟩
      have hs : z 1 ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp h1
      rcases h2 with h2 | h2
      · left; refine ⟨z 1,hs,?_⟩
        have h : parabSheetF (WithLp.toLp 2 ![z 1,(0:ℝ)]) = z := by
          ext i; fin_cases i <;> simp [parabSheetF,h0,h3,h2]
        rw [← h,hF_bd _ hs] <;> rfl
      · right; refine ⟨z 1,hs,?_⟩
        have h : parabSheetG (WithLp.toLp 2 ![(0:ℝ),z 1]) = z := by
          ext i; fin_cases i <;> simp [parabSheetG,h0,h3,h2]
        rw [← h,hG_bd _ hs] <;> rfl
    · rintro (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
      · exact ⟨parabSheetF (WithLp.toLp 2 ![s,(0:ℝ)]),
          ⟨rfl,rfl,abs_le.mpr hs,Or.inl rfl⟩,hF_bd s hs⟩
      · exact ⟨parabSheetG (WithLp.toLp 2 ![(0:ℝ),s]),
          ⟨rfl,rfl,abs_le.mpr hs,Or.inr rfl⟩,hG_bd s hs⟩
  refine ⟨a,b,ha_sub,hb_sub,ρ,Φ,hAopen',hBopen',hρ,hsm,hinj,hbij,hsub,hF',hG',hbdry_eq,?_,?_⟩
  · intro z hz hmem
    have hzK : Φ z ∈ K := hbdry_eq ▸ ⟨z,hz,rfl⟩
    obtain ⟨s,hs,he⟩ := hK_B ⟨hzK,hmem⟩
    exact ⟨s,abs_le.mpr hs,he.symm.trans (ha_arc s).symm⟩
  · intro z hz hmem
    have hzK : Φ z ∈ K := hbdry_eq ▸ ⟨z,hz,rfl⟩
    obtain ⟨s,hs,he⟩ := hK_T ⟨hzK,hmem⟩
    exact ⟨s,abs_le.mpr hs,he.symm.trans (hb_arc s).symm⟩

end
#print axioms thinCollarForPhysicalCircle
end Poincare4DModern.Outer
