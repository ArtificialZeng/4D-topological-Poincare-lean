import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIRootBaseMeridianTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3MeridianGeometry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual transverse parallel shifts of the V3 dual. A regular framed
sphere's exact normal-fiber agreement with the root core is sufficient
for tangent-plane transversality, without differentiating the chosen
continuous meridian patch. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

private theorem shiftSphereParam_atCoord (x : SphereS2) :
    sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := by
  have hnorm1 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hsq : ‖(x : Euc 3)‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  unfold sphereLocalParam4D sphereLocalCoord4D
  split_ifs with hx2
  · have hpos : 0 < 1 + x.1 2 := by linarith
    have hden_eq : 1 + (x.1 0 / (1 + x.1 2)) ^ 2 + (x.1 1 / (1 + x.1 2)) ^ 2 =
        2 / (1 + x.1 2) := by
      field_simp [hpos.ne']; nlinarith
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom]
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']; nlinarith
  · have hx2_neg : x.1 2 < 0 := not_le.mp hx2
    have hpos : 0 < 1 - x.1 2 := by linarith
    have hden_eq : 1 + (x.1 0 / (1 - x.1 2)) ^ 2 + (x.1 1 / (1 - x.1 2)) ^ 2 =
        2 / (1 - x.1 2) := by
      field_simp [hpos.ne']; nlinarith
    ext i; fin_cases i <;> simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']; nlinarith

private lemma shiftSphereParam_cd (s : SphereS2) : ContDiff ℝ ∞ (sphereLocalParam4D s) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · exact contDiff_sphereS2HemisphereMinusOriented

/-- The root's exact normal-fiber realization in a regular framed
sphere implies transversality of their core surfaces at the fiber
center. The two derivatives are restrictions of the same invertible
four-dimensional derivative to its complementary coordinate planes. -/
theorem SmoothModelSurfaceStage4D.transverse_of_exactSphereNormalFiber
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K K' : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (g : CInfFramedSphere M K') (s : SphereS2)
    (c : Euc2) {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (x,v)) ∘ sphereLocalFramedMap4D g x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (hFiber : ∀ w : ClosedD2, g.framing (s,w) = S.baseMap (euc2ProdToEuc4 (c+ρ•w.1,0))) :
    IsManifoldTransverseAt 4
      (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u,0)))
      (sphereLocalCoreMap4D g s) c (sphereLocalCoord4D s) := by
  intro _
  let u₀ := sphereLocalCoord4D s
  let v₀ : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let z₀ := euc2ProdToEuc4 (u₀,(0:Euc2))
  let F := sphereLocalFramedMap4D g s
  let e := chartAt Euc4 (S.baseMap (euc2ProdToEuc4 (c,0)))
  have hz : F z₀ = g.framing (s,v₀) := by
    change g.extMap (sphereLocalParam4D s (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀,(0:Euc2)))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀,(0:Euc2)))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change g.extMap (sphereLocalParam4D s (sphereLocalCoord4D s),0) = _
    rw [shiftSphereParam_atCoord]
    exact g.extMap_eq s v₀
  have hv₀ : g.framing (s,v₀) = S.baseMap (euc2ProdToEuc4 (c,0)) := by
    simpa [v₀] using hFiber v₀
  let L := fderiv ℝ (e ∘ F) z₀
  have hL : Function.Bijective L := by
    have hh := hg s v₀
    rw [hv₀] at hh
    exact hh
  have hFsm : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F :=
    g.contMDiff_extMap.comp (((shiftSphereParam_cd s).comp euc4FstCLM.contDiff).prodMk
      euc4SndCLM.contDiff).contMDiff
  have hsrc : F z₀ ∈ e.source := by
    rw [hz,hv₀]
    exact mem_chart_source Euc4 _
  have heF : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (e ∘ F) z₀ :=
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e.open_source.mem_nhds hsrc)).comp z₀ hFsm.contMDiffAt
  have hLd : HasFDerivAt (e ∘ F) L z₀ :=
    ((contMDiffAt_iff_contDiffAt.mp heF).differentiableAt (by simp)).hasFDerivAt
  let A : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
    ((0 : Euc2 →L[ℝ] Euc2).prod (ρ⁻¹ • ContinuousLinearMap.id ℝ Euc2))
  let B : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2))
  let N : Euc2 → Euc4 := fun u => euc2ProdToEuc4 (u₀,ρ⁻¹ • (u-c))
  let U : Euc2 → Euc4 := fun u => euc2ProdToEuc4 (u,0)
  have hN : HasFDerivAt N A c :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp c ((hasFDerivAt_const u₀ c).prodMk
      (((hasFDerivAt_id (𝕜 := ℝ) c).sub_const c).const_smul ρ⁻¹))
  have hU : HasFDerivAt U B u₀ :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const (0:Euc2) u₀))
  have hN0 : N c = z₀ := by simp [N,z₀]
  have hNC : HasFDerivAt (e ∘ F ∘ N) (L.comp A) c := by
    exact (hN0.symm ▸ hLd).comp c hN
  have hUC : HasFDerivAt (e ∘ F ∘ U) (L.comp B) u₀ := hLd.comp u₀ hU
  have hGerm : (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u,0))) =ᶠ[𝓝 c] F ∘ N := by
    filter_upwards [Metric.ball_mem_nhds c hρ] with u hu
    have hnorm : ‖u-c‖ < ρ := by simpa [Metric.mem_ball,dist_eq_norm] using hu
    let w : ClosedD2 := ⟨ρ⁻¹ • (u-c),mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),inv_mul_eq_div,div_le_one hρ]
      exact hnorm.le)⟩
    have hw : c+ρ•w.1 = u := by
      change c+ρ•(ρ⁻¹ • (u-c)) = u
      rw [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul,add_sub_cancel]
    calc S.baseMap (euc2ProdToEuc4 (u,0)) = S.baseMap (euc2ProdToEuc4 (c+ρ•w.1,0)) := by rw [hw]
      _ = g.framing (s,w) := (hFiber w).symm
      _ = F (N u) := by
        change g.framing (s,w) = g.extMap
          (sphereLocalParam4D s (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀,ρ⁻¹ • (u-c)))).1,
            (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀,ρ⁻¹ • (u-c)))).2)
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change g.framing (s,w) = g.extMap (sphereLocalParam4D s (sphereLocalCoord4D s),w.1)
        rw [shiftSphereParam_atCoord]
        exact (g.extMap_eq s w).symm
  have hCore : sphereLocalCoreMap4D g s = F ∘ U := by
    funext u
    simp [F,U,sphereLocalCoreMap4D,sphereLocalFramedMap4D,euc4ToEuc2Prod_euc2ProdToEuc4]
  change LinearMap.range (fderiv ℝ (e ∘ fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u,0))) c).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D g s) u₀).toLinearMap = ⊤
  rw [(hGerm.fun_comp e).fderiv_eq,hNC.fderiv,hCore,hUC.fderiv,eq_top_iff]
  intro w _
  obtain ⟨x,rfl⟩ := hL.2 w
  let uv := euc4ToEuc2Prod x
  have hsplit : A (ρ • uv.2) + B uv.1 = x := by
    have hsum : ((0,uv.2) : Euc2 × Euc2) + (uv.1,0) = uv := by simp
    change euc2ProdToEuc4 (0,ρ⁻¹ • (ρ • uv.2)) + euc2ProdToEuc4 (uv.1,0) = x
    rw [smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
    change euc2ProdToEuc4CLM (0,uv.2) + euc2ProdToEuc4CLM (uv.1,0) = x
    rw [←map_add,hsum]
    exact euc2ProdToEuc4_euc4ToEuc2Prod x
  have hsum : L (A (ρ • uv.2)) + L (B uv.1) = L x := by rw [←map_add,hsplit]
  exact Submodule.mem_sup.mpr ⟨_,⟨ρ • uv.2,rfl⟩,_,⟨uv.1,rfl⟩,hsum⟩

/-- Small parallel translations of a root patch center can be selected
away from any finite forbidden set, already on one fixed straight ray. -/
theorem exists_smallParallelRootShift (c : Euc2) {R : ℝ} (hR : 0 < R)
    {Z : Set Euc2} (hZ : Z.Finite) :
    ∃ v : Euc2, ‖v‖ ≤ 1/4 ∧ c+R•v ∉ Z := by
  let f : ℝ → Euc2 := fun t => c+R•(t•torusBaseE0)
  have hf : Injective f := by
    intro a b hab
    have h := congrArg (fun z : Euc2 => z 0) hab
    simp only [f,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,torusBaseE0,
      WithLp.ofLp_toLp,Matrix.cons_val_zero,mul_one] at h
    exact mul_left_cancel₀ hR.ne' (add_left_cancel h)
  have hinf : (f '' Ioo (0:ℝ) (1/4)).Infinite :=
    (Set.Ioo_infinite (by norm_num : (0:ℝ)<1/4)).image hf.injOn
  obtain ⟨_,⟨⟨t,ht,rfl⟩,htZ⟩⟩ := (hinf.sdiff hZ).nonempty
  refine ⟨t•torusBaseE0,?_,htZ⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,norm_torusBaseE0,mul_one]
  exact ht.2.le

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.transverse_of_exactSphereNormalFiber
#print axioms Poincare4DModern.Core.exists_smallParallelRootShift

namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- Replace the actual V3 dual family by parallel pushed-off spheres
inside the original framed normal bundles. The exact V3 geometric
handoff (including the original inward collar charts) is preserved;
new hit bases may be chosen outside arbitrary finite forbidden sets.
The new normal width is half the original, not an assertion of
pairwise-disjoint translated normal thickenings. -/
theorem P1BGeometricHandoffV3.exists_shifted_handoff_avoiding
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (Z : OG.κ → Set Euc2) (hZ : ∀ k, (Z k).Finite) :
    ∃ (Q' : P1BGeometricHandoffV3 OG N₀ G_W) (v : OG.κ → Euc2),
      (∀ k, ‖v k‖ ≤ 1/4) ∧
      (∀ k, Q'.hitBase k = Q.hitBase k + Q.patchRadius k • v k) ∧
      (∀ k, Q'.hitBase k ∉ Z k) ∧
      (∀ k, Q'.patchRadius k = Q.patchRadius k / 2) ∧
      (∀ k, Q'.hitSphere k = Q.hitSphere k) ∧
      (∀ k, Q'.patch k = Q.patch k) ∧
      (∀ k, range (Q'.dual k).framing ⊆ range (Q.dual k).framing) ∧
      (∀ (k : OG.κ) (s : SphereS2) (w : ClosedD2),
        ∃ w' : ClosedD2, w'.1 = (1/2:ℝ) • w.1 + v k ∧
          (Q'.dual k).framing (s,w) = (Q.dual k).framing (s,w')) := by
  classical
  choose v hv hvZ using fun k => exists_smallParallelRootShift (Q.hitBase k)
    (Q.patchRadius_pos k) (hZ k)
  let center (k : OG.κ) := Q.hitBase k + Q.patchRadius k • v k
  let rad (k : OG.κ) := Q.patchRadius k / 2
  have hrad (k : OG.κ) : 0 < rad k := half_pos (Q.patchRadius_pos k)
  let g (k : OG.κ) : CInfFramedSphere M OG.obstacleWExt :=
    normalShearSphere (Q.dual k) (fun _ => v k) contDiff_const (fun _ => hv k) (Q.dual_regular k)
  have hReg (k : OG.κ) (s : SphereS2) (w : ClosedD2) : Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((g k).framing (s,w)) ∘ sphereLocalFramedMap4D (g k) s)
        (euc2ProdToEuc4 (sphereLocalCoord4D s,w.1))) :=
    normalShearSphere_bijective_fderiv (Q.dual k) (fun _ => v k) contDiff_const
      (fun _ => hv k) (Q.dual_regular k) s w
  have hshiftNorm (k : OG.κ) (w : ClosedD2) : ‖(1/2:ℝ) • w.1 + v k‖ ≤ 1 := by
    have h1 : ‖(1/2:ℝ) • w.1‖ ≤ 1/2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      exact mul_le_of_le_one_right (by norm_num) (norm_le_one_of_closedD2 w)
    linarith [norm_add_le ((1/2:ℝ) • w.1) (v k), hv k]
  let shifted (k : OG.κ) (w : ClosedD2) : ClosedD2 :=
    ⟨(1/2:ℝ) • w.1 + v k,mem_closedBall_zero_iff.mpr (hshiftNorm k w)⟩
  have hFr (k : OG.κ) (s : SphereS2) (w : ClosedD2) :
      (g k).framing (s,w) = (Q.dual k).framing (s,shifted k w) := by
    change (Q.dual k).extMap (s.1,(1/2:ℝ) • w.1 + v k) = _
    exact (Q.dual k).extMap_eq s (shifted k w)
  have hRange (k : OG.κ) : range (g k).framing ⊆ range (Q.dual k).framing := by
    rintro _ ⟨⟨s,w⟩,rfl⟩
    exact ⟨(s,shifted k w),(hFr k s w).symm⟩
  have hOutside_sub (k : OG.κ) :
      (g k).framing '' {x : SphereS2 × ClosedD2 | x.1 ∉ range (Q.patch k)} ⊆
      (Q.dual k).framing '' {x : SphereS2 × ClosedD2 | x.1 ∉ range (Q.patch k)} := by
    rintro _ ⟨⟨s,w⟩,hs,rfl⟩
    exact ⟨(s,shifted k w),hs,(hFr k s w).symm⟩
  have hvR (k : OG.κ) : ‖Q.patchRadius k • v k‖ ≤ Q.patchRadius k / 4 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Q.patchRadius_pos k)]
    linarith [mul_le_mul_of_nonneg_left (hv k) (Q.patchRadius_pos k).le]
  have hRoom (k : OG.κ) : ‖center k‖ + rad k < 1 := by
    dsimp [center,rad]
    linarith [norm_add_le (Q.hitBase k) (Q.patchRadius k • v k),hvR k,
      Q.hit_room k,Q.patchRadius_pos k]
  have hClear (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus) :
      punctureRadius (G_W k).stage1.toThickened.genus + rad k <
        ‖center k-punctureCenter (G_W k).stage1.toThickened.genus j‖ := by
    have htri := norm_sub_le (center k-punctureCenter (G_W k).stage1.toThickened.genus j)
      (Q.patchRadius k • v k)
    rw [show center k-punctureCenter (G_W k).stage1.toThickened.genus j-Q.patchRadius k • v k =
      Q.hitBase k-punctureCenter (G_W k).stage1.toThickened.genus j by dsimp [center]; abel] at htri
    dsimp [rad]
    linarith [htri,hvR k,Q.hit_avoids_punctures k j,Q.patchRadius_pos k]
  have hStrict (k : OG.κ) : center k ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus :=
    ⟨by linarith [hRoom k,hrad k],fun j => by linarith [hClear k j,hrad k]⟩
  have hProd (k : OG.κ) (u w : ClosedD2) :
      (g k).framing (Q.patch k u,w) = (G_W k).stage1.baseMap
        (euc2ProdToEuc4 (center k+rad k • w.1,u.1)) := by
    rw [hFr,Q.product_patch]
    have he : Q.hitBase k + Q.patchRadius k • (shifted k w).1 = center k + rad k • w.1 := by
      change Q.hitBase k + Q.patchRadius k • ((1/2:ℝ) • w.1 + v k) =
        Q.hitBase k + Q.patchRadius k • v k + (Q.patchRadius k/2) • w.1
      rw [smul_add,smul_smul,show Q.patchRadius k*(1/2)=Q.patchRadius k/2 by ring]
      abel
    rw [he]
  let o : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have hHit (k : OG.κ) : (G_W k).stage1.baseMap (euc2ProdToEuc4 (center k,0)) =
      (g k).core (Q.hitSphere k) := by
    have hh := hProd k o o
    rw [show Q.patch k o = Q.hitSphere k from Q.patch_center k] at hh
    change (g k).core (Q.hitSphere k) = _ at hh
    simpa [o] using hh.symm
  have hPre (k : OG.κ) (s : SphereS2) : (g k).core s ∈ (G_W k).stage1.toThickened.coreSurface →
      s = Q.hitSphere k := by
    intro hs
    by_cases hp : s ∈ range (Q.patch k)
    · obtain ⟨u,rfl⟩ := hp
      have he : (g k).core (Q.patch k u) = (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (center k,u.1)) := by
        have hh := hProd k u o
        change (g k).core (Q.patch k u) = _ at hh
        simpa [o] using hh
      rw [he] at hs
      have hz := ((G_W k).strictBase_core_and_higher (hStrict k) u).2.1.mp hs
      have hu : u = o := Subtype.ext hz
      rw [hu]
      exact Q.patch_center k
    · have hm : (g k).core s ∈ (g k).framing '' {x : SphereS2 × ClosedD2 | x.1 ∉ range (Q.patch k)} :=
        ⟨(s,o),hp,rfl⟩
      have hb : (g k).core s ∈ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier :=
        Or.inl (Or.inl ((G_W k).stage1.toThickened.coreSurface_subset hs))
      exact (Set.disjoint_left.mp (Q.dual_outside_patch_clear k) (hOutside_sub k hm) hb).elim
  have hHitIn (k : OG.κ) : (g k).core (Q.hitSphere k) ∈ (G_W k).stage1.toThickened.coreSurface := by
    rw [←hHit]
    exact ((G_W k).strictBase_core_and_higher (hStrict k) o).2.1.mpr rfl
  have hUnique (k : OG.κ) : range (g k).core ∩ (G_W k).stage1.toThickened.coreSurface =
      {(g k).core (Q.hitSphere k)} := by
    ext x
    constructor
    · rintro ⟨⟨s,rfl⟩,hs⟩
      rw [hPre k s hs]
      exact mem_singleton _
    · rintro rfl
      exact ⟨⟨Q.hitSphere k,rfl⟩,hHitIn k⟩
  have hTrans (k : OG.κ) : IsManifoldTransverseAt 4
      (fun z : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (z,0)))
      (sphereLocalCoreMap4D (g k) (Q.hitSphere k)) (center k) (sphereLocalCoord4D (Q.hitSphere k)) := by
    apply (G_W k).stage1.transverse_of_exactSphereNormalFiber (g k) (Q.hitSphere k)
      (center k) (hrad k) (hReg k)
    intro w
    have hh := hProd k o w
    rw [show Q.patch k o = Q.hitSphere k from Q.patch_center k] at hh
    exact hh
  have hSign (k : OG.κ) : |manifoldTransverseSign4D P.orient
      (fun z : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (z,0)))
      (sphereLocalCoreMap4D (g k) (Q.hitSphere k)) (center k) (sphereLocalCoord4D (Q.hitSphere k))|=1 := by
    have he : sphereLocalCoreMap4D (g k) (Q.hitSphere k) (sphereLocalCoord4D (Q.hitSphere k)) =
        (g k).core (Q.hitSphere k) := by
      unfold sphereLocalCoreMap4D
      rw [shiftSphereParam_atCoord]
      exact (g k).extMap_eq (Q.hitSphere k) o
    exact v3_abs_sign_of_transverse P.orient ((hHit k).trans he.symm) (hTrans k)
  let Q' : P1BGeometricHandoffV3 OG N₀ G_W :=
    { Q with
      dual := g
      dual_regular := hReg
      dual_sub := fun k => (hRange k).trans (Q.dual_sub k)
      hitBase := center
      patchRadius := rad
      patchRadius_pos := hrad
      hit_room := hRoom
      hit_avoids_punctures := hClear
      product_patch := hProd
      hit_eq := hHit
      hit_unique := hUnique
      hit_preimage_unique := hPre
      hit_transverse := hTrans
      hit_sign := hSign
      dual_outside_patch_clear := fun k => (Q.dual_outside_patch_clear k).mono_left (hOutside_sub k)
      dual_higherA_clear := fun k j => (Q.dual_higherA_clear k j).mono_left (hRange k)
      dual_higherB_clear := fun k j => (Q.dual_higherB_clear k j).mono_left (hRange k)
      dual_foreign_body_clear := fun k l h => (Q.dual_foreign_body_clear k l h).mono_left (hRange k)
      dual_caps_clear := fun k l => (Q.dual_caps_clear k l).mono_left (hRange k)
      dual_protected_collar_clear := fun k => (Q.dual_protected_collar_clear k).mono_left (hRange k) }
  exact ⟨Q',v,hv,fun _ => rfl,hvZ,fun _ => rfl,fun _ => rfl,fun _ => rfl,hRange,
    fun k s w => ⟨shifted k w,rfl,hFr k s w⟩⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_shifted_handoff_avoiding

namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- The actual zero-section map of a root's strict punctured base is
injective; all its non-seam points are in the given core. -/
theorem SmoothModelSurfaceStage4D.strictBaseCore_injOn
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b) :
    InjOn (fun p : Euc2 => S.baseMap (euc2ProdToEuc4 (p,0)))
      (strictRootPuncturedBase S.toThickened.genus) := by
  intro p hp q hq he
  let o : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let P : StandardHandle := (⟨p,mem_closedBall_zero_iff.mpr hp.1.le⟩,o)
  let Q : StandardHandle := (⟨q,mem_closedBall_zero_iff.mpr hq.1.le⟩,o)
  have hP : P ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j => (hp.2 j).le
  have hQ : Q ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j => (hq.2 j).le
  have h := S.injOn_base ⟨P,hP,rfl⟩ ⟨Q,hQ,rfl⟩ he
  exact congrArg (fun z : StandardHandle => z.1.1) (isEmbedding_handleToEuc4.injective h)

/-- Finitely many preimages at the root core of any moving framed disk
produce only finitely many bad strict root-base coordinates. No
injectivity of the moving disk, and no transversality, is required. -/
theorem SmoothModelHeight2Grope4D.finite_strictBaseRootHits
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K K' : Set M} {b : FramedDiskBoundary M K} {bD : FramedDiskBoundary M K'}
    (G : SmoothModelHeight2Grope4D b) (D : CInfFramedDisc bD)
    (hRootFin : {u : ClosedD2 | D.core u ∈ G.stage1.toThickened.coreSurface}.Finite) :
    {p : Euc2 | p ∈ strictRootPuncturedBase G.stage1.toThickened.genus ∧
      G.stage1.baseMap (euc2ProdToEuc4 (p,0)) ∈ range D.core}.Finite := by
  let f : Euc2 → M := fun p => G.stage1.baseMap (euc2ProdToEuc4 (p,0))
  let T : Set Euc2 := {p | p ∈ strictRootPuncturedBase G.stage1.toThickened.genus ∧ f p ∈ range D.core}
  have hsub : f '' T ⊆ D.core '' {u : ClosedD2 | D.core u ∈ G.stage1.toThickened.coreSurface} := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨u,hu⟩ := hp.2
    have hcore : f p ∈ G.stage1.toThickened.coreSurface :=
      (G.strictBase_core_and_higher hp.1 ⟨0,mem_closedBall_self zero_le_one⟩).2.1.mpr rfl
    exact ⟨u,show D.core u ∈ G.stage1.toThickened.coreSurface from hu.symm ▸ hcore,hu⟩
  exact ((hRootFin.image D.core).subset hsub).of_finite_image
    (G.stage1.strictBaseCore_injOn.mono (fun _ h => h.1))

/-- For any finite family of moving caps at a specified root, a
shifted *actual V3 handoff* can be chosen so that its new root hit
misses every moving core. This removes the prescribed endpoint
collision condition from the root tubing procedure. -/
theorem P1BGeometricHandoffV3.exists_shifted_handoff_avoiding_cap_hits
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {K' : Set M} {J : Type} [Finite J] {bD : J → FramedDiskBoundary M K'}
    (D : ∀ j, SmoothCap4D (bD j))
    (hRootFin : ∀ j, {u : ClosedD2 | (D j).disc.core u ∈ (G_W k).stage1.toThickened.coreSurface}.Finite) :
    ∃ Q' : P1BGeometricHandoffV3 OG N₀ G_W,
      (∀ j, (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q'.hitBase k,0)) ∉ range (D j).disc.core) ∧
      (∀ l, range (Q'.dual l).framing ⊆ range (Q.dual l).framing) ∧
      (∀ l, Q'.patchRadius l = Q.patchRadius l / 2) ∧
      (∀ l, Q'.hitSphere l = Q.hitSphere l) ∧
      (∀ l, Q'.patch l = Q.patch l) := by
  classical
  let T (j : J) : Set Euc2 := {p | p ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus ∧
    (G_W k).stage1.baseMap (euc2ProdToEuc4 (p,0)) ∈ range (D j).disc.core}
  have hT (j : J) : (T j).Finite := (G_W k).finite_strictBaseRootHits (D j).disc (hRootFin j)
  let Z : OG.κ → Set Euc2 := fun l => if l=k then ⋃ j, T j else ∅
  have hZ (l : OG.κ) : (Z l).Finite := by
    by_cases h : l=k
    · simpa [Z,h] using (Set.finite_iUnion hT)
    · simp [Z,h]
  obtain ⟨Q',v,hv,hvBase,hvAvoid,hvRad,hvSphere,hvPatch,hRange,hFr⟩ := Q.exists_shifted_handoff_avoiding Z hZ
  refine ⟨Q',?_,hRange,hvRad,hvSphere,hvPatch⟩
  intro j hj
  have hStrict : Q'.hitBase k ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus := by
    refine ⟨?_,fun l => ?_⟩
    · linarith [Q'.hit_room k,Q'.patchRadius_pos k]
    · linarith [Q'.hit_avoids_punctures k l,Q'.patchRadius_pos k]
  apply hvAvoid k
  have hmem : Q'.hitBase k ∈ ⋃ j, T j := mem_iUnion.mpr ⟨j,⟨hStrict,hj⟩⟩
  simpa [Z] using hmem

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.strictBaseCore_injOn
#print axioms Poincare4DModern.Core.SmoothModelHeight2Grope4D.finite_strictBaseRootHits
#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_shifted_handoff_avoiding_cap_hits
