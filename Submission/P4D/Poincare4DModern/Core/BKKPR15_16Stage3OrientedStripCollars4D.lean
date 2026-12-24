import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MixedStripCollars4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3StripOrientation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Normalize the actual Whitney-strip coordinates by reversing the disc's
transverse coordinate if necessary. The two guide arcs and their physical
strips do not change. The signed pairing and the constant orientation of
smooth coordinate changes then give the exact model signs. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

private theorem stage3_chart_diff_2d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc 2 → M}
    (hf : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f) (x : Euc 2) :
    DifferentiableAt ℝ (chartAt Euc4 (f x) ∘ f) x :=
  (contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp x
        hf.contMDiffAt).differentiableAt (by simp)

private lemma modelCore_decomp (p : Euc 2) :
    (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (p,0) := by
  ext j; fin_cases j <;> rfl

private lemma stage3_flipEuc2_false (x : Euc 2) :
    flipEuc2 false x = x := by
  ext j; fin_cases j <;> simp [flipEuc2]

private lemma stage3_flip_sign (b : Bool) (x : Euc 2) :
    (if 0 < LinearMap.det (fderiv ℝ (flipEuc2CLE b : Euc 2 → Euc 2) x).toLinearMap
      then (1:ℤ) else -1) = if b then -1 else 1 := by
  have hdet : LinearMap.det (fderiv ℝ (flipEuc2CLE b : Euc 2 → Euc 2) x).toLinearMap =
      if b then -1 else 1 := by
    rw [(flipEuc2CLE b).hasFDerivAt.fderiv]
    let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
    cases b <;> simp [B, flipEuc2CLE, flipEuc2, LinearMap.toMatrix_apply]
  rw [hdet]
  cases b <;> norm_num

section ActualStrips

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

def stripDiscEndpoint (b : Bool) : Euc 2 :=
  WithLp.toLp 2 ![(if b then 1 else -1 : ℝ),0]

def stripSphereEndpoint (b : Bool) : Euc 2 :=
  WithLp.toLp 2 ![(0:ℝ),(if b then 1 else -1 : ℝ)]

def discStripCore (k : D.κ) (p : Euc 2) : M :=
  D.discStripMap k (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0])

def sphereStripCore (k : D.κ) (p : Euc 2) : M :=
  D.sphereStripMap k (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0])

private lemma discStripCore_eq (k : D.κ) :
    D.discStripCore k = (discCoreMap4D (S.F₁ (D.pair k).disc)) ∘ D.discStripBase k := by
  funext p
  unfold discStripCore discStripMap stage3StripBaseLift
  rw [modelCore_decomp]
  simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  rfl

private def sphereNorthCore (k : D.κ) (p : Euc 2) : M :=
  (S.G₁ (D.pair k).sphere).extMap (sphereReflectTo (D.sphereNorth k) (sphereS2HemispherePlus p),0)

private lemma sphereStripCore_eq (k : D.κ) :
    D.sphereStripCore k = D.sphereNorthCore k ∘ D.sphereStripBase k := by
  funext p
  unfold sphereStripCore sphereStripMap
  rw [modelCore_decomp, euc4ToEuc2Prod_euc2ProdToEuc4]
  simp [sphereNorthCore, stage3_flipEuc2_false]

private lemma discStripBase_endpoint (k : D.κ) (b : Bool) :
    D.discStripBase k (stripDiscEndpoint b) = (D.pair k).discPoint b := by
  unfold discStripBase
  simp only [Function.comp_apply]
  have h (b : Bool) : stage3ArcAffine (D.discY k) false (stripDiscEndpoint b) =
      WithLp.toLp 2 ![(if b then 1/4 else -(1/4) : ℝ), D.discY k] := by
    cases b <;> ext j <;> fin_cases j <;> norm_num [stripDiscEndpoint, stage3ArcAffine]
  rw [h]
  cases b
  · exact D.discLo k
  · exact D.discHi k

private lemma sphereStripBase_endpoint (k : D.κ) (b : Bool) :
    sphereReflectTo (D.sphereNorth k)
      (sphereS2HemispherePlus (D.sphereStripBase k (stripSphereEndpoint b))) =
        ((D.pair k).spherePoint b).1 := by
  unfold sphereStripBase
  have h (b : Bool) : stage3ArcAffine (D.sphereY k) true (stripSphereEndpoint b) =
      WithLp.toLp 2 ![(if b then 1/4 else -(1/4) : ℝ), D.sphereY k] := by
    cases b <;> ext j <;> fin_cases j <;> norm_num [stripSphereEndpoint, stage3ArcAffine]
  rw [h]
  cases b
  · exact D.sphereLo k
  · exact D.sphereHi k

/-- Both crossings in the chosen Whitney strips have the same global
orientation factor times their original algebraic intersection signs. -/
theorem stripCore_const_pair_sign (k : D.κ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ b : Bool, manifoldTransverseSign4D P.orient
        (D.discStripCore k) (D.sphereStripCore k)
        (stripDiscEndpoint b) (stripSphereEndpoint b) = ε * signToInt b := by
  obtain ⟨εD, hεD, hD⟩ := stage3_const_sign_of_regular_plane_map (D.discStripBase k)
    (D.discStripBase_regular k).1 (D.discStripBase_regular k).2
  obtain ⟨εS, hεS, hS⟩ := stage3_const_sign_of_regular_plane_map (D.sphereStripBase k)
    (D.sphereStripBase_regular k).1 (D.sphereStripBase_regular k).2
  obtain ⟨εN, hεN, hN⟩ := stage3_sphere_plus_constant_sign (D.sphereNorth k)
  refine ⟨εD * εS * εN, by rcases hεD with h1|h1 <;> rcases hεS with h2|h2 <;>
    rcases hεN with h3|h3 <;> simp [h1,h2,h3], ?_⟩
  intro b
  let F := discCoreMap4D (S.F₁ (D.pair k).disc)
  let G := D.sphereNorthCore k
  let p := stripDiscEndpoint b
  let q := stripSphereEndpoint b
  let x := (D.pair k).discPoint b
  let y := (D.pair k).spherePoint b
  have hx : D.discStripBase k p = x.1 := D.discStripBase_endpoint k b
  let u : SphereS2 := ⟨sphereReflectTo (D.sphereNorth k)
    (sphereS2HemispherePlus (D.sphereStripBase k q)),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
  have hu : u = y := Subtype.ext (D.sphereStripBase_endpoint k b)
  have hFv : F (D.discStripBase k p) = (S.F₁ (D.pair k).disc).core x := by
    rw [hx]; exact discCoreMap4D_eq_core _ _
  have hGv : G (D.sphereStripBase k q) = (S.G₁ (D.pair k).sphere).core y := by
    change (S.G₁ (D.pair k).sphere).extMap (u.1,0) = _
    rw [hu]
    exact (S.G₁ (D.pair k).sphere).extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩
  have heq : F (D.discStripBase k p) = G (D.sphereStripBase k q) :=
    hFv.trans (((D.pair k).same_image b).trans hGv.symm)
  have hFsm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ F :=
    (S.F₁ (D.pair k).disc).contMDiff_extMap.comp
      (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hGsm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ G :=
    (S.G₁ (D.pair k).sphere).contMDiff_extMap.comp
      (((contDiff_sphereReflectTo (D.sphereNorth k)).comp contDiff_sphereS2HemispherePlus).prodMk
        contDiff_const).contMDiff
  rw [D.discStripCore_eq, D.sphereStripCore_eq]
  change manifoldTransverseSign4D P.orient (F ∘ D.discStripBase k)
    (G ∘ D.sphereStripBase k) p q = _
  rw [manifoldTransverseSign4D_comp_diffeo_left P.orient
    (stage3_chart_diff_2d hFsm _) ((D.discStripBase_regular k).1.differentiable (by simp) p)
      (det_ne_zero_of_bijective_euc2 ((D.discStripBase_regular k).2 p)), hD]
  rw [← manifoldTransverseSign4D_swap P.orient
    (show F (D.discStripBase k p) = (G ∘ D.sphereStripBase k) q from heq)]
  rw [manifoldTransverseSign4D_comp_diffeo_left P.orient
    (stage3_chart_diff_2d hGsm _) ((D.sphereStripBase_regular k).1.differentiable (by simp) q)
      (det_ne_zero_of_bijective_euc2 ((D.sphereStripBase_regular k).2 q)), hS]
  have hNU : (S.G₁ (D.pair k).sphere).core u = F (D.discStripBase k p) := by
    rw [hu, hFv]
    exact ((D.pair k).same_image b).symm
  have hsN := hN P.orient (S.G₁ (D.pair k).sphere) F (D.sphereStripBase k q)
    (D.discStripBase k p) hNU
  change manifoldTransverseSign4D P.orient G F (D.sphereStripBase k q) (D.discStripBase k p) =
    εN * manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (S.G₁ (D.pair k).sphere) u)
      F (sphereLocalCoord4D u) (D.discStripBase k p) at hsN
  rw [hsN, hu,hx]
  have hloc : sphereLocalCoreMap4D (S.G₁ (D.pair k).sphere) y (sphereLocalCoord4D y) =
      (S.G₁ (D.pair k).sphere).core y := by
    simp only [sphereLocalCoreMap4D, sphereLocalParam4D, sphereLocalCoord4D]
    by_cases hz : 0 ≤ y.1 2
    · rw [ite_eq_left hz, ite_eq_left hz]
      have hh := sphereS2HemispherePlus_uPlus (y := y) (by linarith)
      change (S.G₁ (D.pair k).sphere).extMap (sphereS2HemispherePlus (sphereUPlus y), 0) = _
      rw [hh]; exact (S.G₁ (D.pair k).sphere).extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
    · rw [ite_eq_right hz, ite_eq_right hz]
      have hh := sphereS2HemisphereMinusOriented_uMinus (y := y) (by linarith)
      change (S.G₁ (D.pair k).sphere).extMap (sphereS2HemisphereMinusOriented (sphereUMinus y), 0) = _
      rw [hh]; exact (S.G₁ (D.pair k).sphere).extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
  have heq' : F x.1 =
      sphereLocalCoreMap4D (S.G₁ (D.pair k).sphere) y (sphereLocalCoord4D y) := by
    rw [hloc, show F x.1 = (S.F₁ (D.pair k).disc).core x from discCoreMap4D_eq_core _ _]
    exact (D.pair k).same_image b
  rw [manifoldTransverseSign4D_swap P.orient heq']
  have hsig : manifoldTransverseSign4D P.orient F
      (sphereLocalCoreMap4D (S.G₁ (D.pair k).sphere) y) x.1 (sphereLocalCoord4D y) =
        signToInt b := (D.pair k).signed b
  rw [hsig]; ring

/-- Reverse only the transverse coordinate of the disc strip, leaving the
arc and full framing neighborhoods geometrically unchanged. -/
def orientedDiscStripMap (k : D.κ) (b : Bool) : Euc4 → M :=
  D.discStripMap k ∘ stage3StripBaseLift (flipEuc2 b)

private lemma orientedDiscStripCore_eq (k : D.κ) (b : Bool) :
    (fun p : Euc 2 => D.orientedDiscStripMap k b (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0])) =
      D.discStripCore k ∘ flipEuc2CLE b := by
  funext p
  unfold orientedDiscStripMap stage3StripBaseLift discStripCore
  rw [modelCore_decomp, Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [Function.comp_apply]
  rw [modelCore_decomp]
  rfl

theorem exists_normalized_strip_signs (k : D.κ) :
    ∃ b : Bool, ∀ s : Bool,
      manifoldTransverseSign4D P.orient
        (fun p : Euc 2 => D.orientedDiscStripMap k b (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0]))
        (D.sphereStripCore k) (stripDiscEndpoint s) (stripSphereEndpoint s) = signToInt s := by
  obtain ⟨ε, hε, hs⟩ := D.stripCore_const_pair_sign k
  let b := ε = -1
  let b' : Bool := decide b
  have hflip : (if b' then (-1:ℤ) else 1) * ε = 1 := by
    rcases hε with h|h <;> simp [b',b,h]
  refine ⟨b', fun s => ?_⟩
  have hfix : flipEuc2CLE b' (stripDiscEndpoint s) = stripDiscEndpoint s := by
    ext j; cases b' <;> cases s <;> fin_cases j <;> simp [stripDiscEndpoint,flipEuc2CLE,flipEuc2]
  have hsm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (D.discStripCore k) := by
    have hparam : ContDiff ℝ ∞ (fun p : Euc 2 => (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0] : Euc4)) := by
      convert euc4ProdCLE.symm.contDiff.comp
        (contDiff_id.prodMk (contDiff_const (c := (0:Euc 2)))) using 1
      exact funext modelCore_decomp
    exact (D.discStripMap_smooth k).comp hparam.contMDiff
  rw [D.orientedDiscStripCore_eq]
  rw [manifoldTransverseSign4D_comp_diffeo_left P.orient (stage3_chart_diff_2d hsm _)
    (flipEuc2CLE b').differentiableAt
    (by rw [(flipEuc2CLE b').hasFDerivAt.fderiv]; exact det_ne_zero_of_bijective_euc2 (flipEuc2CLE b').bijective),
    stage3_flip_sign, hfix, hs, ← mul_assoc, hflip, one_mul]

private lemma stage3StripFlip_apply (b : Bool) (z : Euc4) :
    stage3StripBaseLift (flipEuc2 b) z =
      (WithLp.toLp 2 ![z 0,(if b then -(z 1) else z 1),z 2,z 3] : Euc4) := by
  cases b <;> ext j <;> fin_cases j <;> simp [stage3StripBaseLift,flipEuc2,euc4ToEuc2Prod,euc2ProdToEuc4,mkEuc2,mkEuc4]

private lemma stage3StripFlip_abs (b : Bool) (z : Euc4) (j : Fin 4) :
    |stage3StripBaseLift (flipEuc2 b) z j| = |z j| := by
  rw [stage3StripFlip_apply]
  cases b <;> fin_cases j <;> simp

private theorem orientedDiscStripMap_regular_all (k : D.κ) (b : Bool) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D.orientedDiscStripMap k b) ∧
      ∀ z : Euc4, |z 0| < 1 + D.stripRadius k → |z 1| < D.stripRadius k →
        |z 2| < D.stripRadius k → |z 3| < D.stripRadius k →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (D.orientedDiscStripMap k b z) ∘
          D.orientedDiscStripMap k b) z) := by
  have hbij : ∀ q, Function.Bijective (fderiv ℝ (flipEuc2 b) q) := by
    intro q
    change Function.Bijective (fderiv ℝ (flipEuc2CLE b : Euc 2 → Euc 2) q)
    rw [(flipEuc2CLE b).hasFDerivAt.fderiv]
    exact (flipEuc2CLE b).bijective
  have h := stage3_strip_regular_of_base_change (D.discStripMap k) (D.discStripMap_smooth k)
    (flipEuc2 b) (flipEuc2_contDiff b) hbij
  refine ⟨h.1, fun z h0 h1 h2 h3 => h.2 z ?_⟩
  apply D.discStripMap_regular
  all_goals rw [stage3StripFlip_abs]
  all_goals assumption

lemma orientedDiscStripMap_on_arc (k : D.κ) (b : Bool) (s : ℝ) :
    D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,(0:ℝ),0,0]) =
      D.discStripMap k (WithLp.toLp 2 ![s,(0:ℝ),0,0]) := by
  unfold orientedDiscStripMap
  rw [Function.comp_apply, stage3StripFlip_apply]
  congr 1
  cases b <;> ext j <;> fin_cases j <;> simp

/-- The actual chosen arcs admit a controlled embedded smooth ambient
Whitney collar, now with no sign assumptions at all. A Boolean choice
reverses only the disc strip's transverse coordinate. -/
theorem exists_oriented_controlled_collar_on_strips (k : D.κ) {N : Set M}
    (hIN : D.image k ⊆ interior N) :
    ∃ (b : Bool) (ρ_c : ℝ) (Φ_col : Euc4 → M),
      0 < ρ_c ∧ ρ_c < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ interior N ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) := by
  obtain ⟨b, hs⟩ := D.exists_normalized_strip_signs k
  have hsign_pos : manifoldTransverseSign4D P.orient
      (fun p : Euc 2 => D.orientedDiscStripMap k b (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0]))
      (fun p : Euc 2 => D.sphereStripMap k (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0]))
      (WithLp.toLp 2 ![(1:ℝ),0]) (WithLp.toLp 2 ![(0:ℝ),1]) = 1 := by
    change manifoldTransverseSign4D P.orient _ (D.sphereStripCore k) _ _ = _
    simpa [stripDiscEndpoint,stripSphereEndpoint,signToInt] using hs true
  have hsign_neg : manifoldTransverseSign4D P.orient
      (fun p : Euc 2 => D.orientedDiscStripMap k b (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0]))
      (fun p : Euc 2 => D.sphereStripMap k (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0]))
      (WithLp.toLp 2 ![(-1:ℝ),0]) (WithLp.toLp 2 ![(0:ℝ),-1]) = -1 := by
    change manifoldTransverseSign4D P.orient _ (D.sphereStripCore k) _ _ = _
    simpa [stripDiscEndpoint,stripSphereEndpoint,signToInt] using hs false
  have hneg : D.orientedDiscStripMap k b (WithLp.toLp 2 ![(-1:ℝ),0,0,0]) =
      D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),-1,0,0]) := by
    rw [D.orientedDiscStripMap_on_arc]; exact D.stripMap_endpoint_eq k false
  have hpos : D.orientedDiscStripMap k b (WithLp.toLp 2 ![(1:ℝ),0,0,0]) =
      D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),1,0,0]) := by
    rw [D.orientedDiscStripMap_on_arc]; exact D.stripMap_endpoint_eq k true
  have hinj : Set.InjOn (fun s : ℝ => D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,(0:ℝ),0,0]))
      (Set.Icc (-1) 1) := by
    intro s hs t ht heq
    apply D.discStripMap_inj_arc k hs ht
    simpa only [D.orientedDiscStripMap_on_arc] using heq
  have hmeet : ∀ s ∈ Set.Icc (-1:ℝ) 1, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,(0:ℝ),0,0]) =
        D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),t,0,0]) →
      (s = -1 ∧ t = -1) ∨ (s = 1 ∧ t = 1) := by
    intro s hs t ht heq
    apply D.stripMap_arcs_meet k s t hs ht
    simpa only [D.orientedDiscStripMap_on_arc] using heq
  obtain ⟨ρ, Φ, hρ, hρlt, hsm, hΦinj, hbij, hN, hF, hG⟩ :=
    exists_whitney_circle_collar_chart_4d P.orient isOpen_interior
      (D.stripRadius_pos k) (D.stripRadius_lt k)
      (D.orientedDiscStripMap_regular_all k b).1.contMDiffOn
      (D.sphereStripMap_smooth k).contMDiffOn
      (D.orientedDiscStripMap_regular_all k b).2
      (fun z _ _ h2 h3 => D.sphereStripMap_regular k z h2 h3)
      hneg hpos hinj (D.sphereStripMap_inj_arc k) hmeet
      (fun s hs => hIN (Or.inl ⟨stripClock s hs,
        ((D.orientedDiscStripMap_on_arc k b s).trans (D.discStripMap_on_arc k s hs)).symm⟩))
      (fun s hs => hIN (Or.inr ⟨stripClock s hs, (D.sphereStripMap_on_arc k s hs).symm⟩))
      hsign_pos hsign_neg
  exact ⟨b,ρ,Φ,hρ,by linarith [D.stripRadius_lt k],hsm,hΦinj,hbij,hN,hF,hG⟩

/-- The actual mixed Whitney discs exist at the reserved scale; finite probe
curves and points and smooth probe surfaces may simultaneously be included
in the relative generic immersion theorem. No arbitrary collar or strip
geometry is postulated. -/
theorem exists_oriented_framedWhitneyDisc_on_strips (k : D.κ) (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    {N : Set M}
    (hIN : D.image k ⊆ interior N)
    (hNsmall : HasControlDiameter r (stage3WhitneyLoopRadius δW) N)
    (hNavoid : Disjoint N (K ∪ ⋃ i, Set.range (P.boundary i).map))
    {B : ℕ} {surf : Fin B → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C : ℕ} {K_c : Fin C → Set (Euc 1)} {curve : Fin C → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)) :
    ∃ (b : Bool) (ρ_c : ℝ) (Φ_col : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW
        (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ_c Φ_col),
      0 < ρ_c ∧ ρ_c < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ interior N ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) ∧
      (∀ (j : Fin B), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p y) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4), W.wCore p ∉ P_pts) ∧
      (∀ (c : Fin C), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ t ∈ K_c c, W.wCore p ≠ curve c t) := by
  obtain ⟨b,ρ,Φ,hρ,hρlt,hsm,hinj,hbij,hN,hF,hG⟩ :=
    D.exists_oriented_controlled_collar_on_strips k hIN
  obtain ⟨W, hsurf, hpts, hcurves⟩ :=
    stage3_framedWhitneyDisc_from_prepared_collar P δW hgeom hNsmall hNavoid
      hρ hρlt hsm hinj hbij (hN.trans interior_subset) hsurf_sm hP_fin hKc_cpt hcurve_sm
  exact ⟨b,ρ,Φ,W,hρ,hρlt,hsm,hinj,hbij,hN,hF,hG,hsurf,hpts,hcurves⟩

end Stage3MixedWhitneyArcs
end ActualStrips
#print axioms Stage3MixedWhitneyArcs.stripCore_const_pair_sign
#print axioms Stage3MixedWhitneyArcs.exists_normalized_strip_signs
#print axioms Stage3MixedWhitneyArcs.exists_oriented_controlled_collar_on_strips
#print axioms Stage3MixedWhitneyArcs.exists_oriented_framedWhitneyDisc_on_strips
end Poincare4DModern.Core
