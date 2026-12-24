import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ArchSignsOnAttachingSphere5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CanonicalPrepared5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Selected canonical prepared Clifford input with the actual opposite
oriented arch intersections (needed to orient the two partner caps). -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

theorem step3_liftedModelArchSigns_annular_omit
    (orient : SmoothOrientation4D M)
    (E : Euc4→M)
    (hE : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E whitneyModelOuterThickOpen)
    (hbij : ∀ z∈whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hinj : Set.InjOn E whitneyModelOuterThickOpen)
    (g : AnnularCInfFramedSphere M ∅) (hg_inj : Injective g.core)
    (hg_reg : ∀ (w : SphereS2) (v : ClosedD2),Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (w,v)) ∘ annularSphereLocalFramedMap4D g w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (hExact : Set.range g.core ∩ E '' whitneyModelOuterThickOpen =
      E '' {z ∈ whitneyModelOuterThickOpen | z 1=2-2*(z 0)^2 ∧ z 3=0})
    (omitted : SphereS2) (homit : g.core omitted∉E '' whitneyModelOuterThickOpen)
    {m : ℕ} (hm : 1≤m)
    (hR : thinSuperEllipsoidArchHitRadius m (1/4096) < 1+1/4096) :
    let pNeg : Euc 2 := WithLp.toLp 2 ![0,-thinSuperEllipsoidArchHitRadius m (1/4096)]
    let pPos : Euc 2 := WithLp.toLp 2 ![0,thinSuperEllipsoidArchHitRadius m (1/4096)]
    let wNeg := thinSuperEllipsoidArchNegPt m (1/4096) hm (by norm_num)
    let wPos := thinSuperEllipsoidArchPosPt m (1/4096) hm (by norm_num)
    let L := thinSuperEllipsoidSphere4D m (1/4096) hm (by norm_num) (by norm_num)
    ∃ qNeg qPos : SphereS2,
      g.core qNeg = E (archSheet4D pNeg) ∧
      g.core qPos = E (archSheet4D pPos) ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qNeg)
        (E ∘ sphereLocalCoreMap4D L wNeg) (sphereLocalCoord4D qNeg) (sphereLocalCoord4D wNeg) ≠ 0 ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qNeg)
        (E ∘ sphereLocalCoreMap4D L wNeg) (sphereLocalCoord4D qNeg) (sphereLocalCoord4D wNeg) =
      -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qPos)
        (E ∘ sphereLocalCoreMap4D L wPos) (sphereLocalCoord4D qPos) (sphereLocalCoord4D wPos) := by
  intro pNeg pPos wNeg wPos L
  obtain ⟨Φ,hΦ⟩ := exists_so3ToSouthPoleDiffeo omitted
  let G := g.reparamS2 Φ
  have hGinj : Injective G.core := hg_inj.comp Φ.toHomeomorph.injective
  have hGreg := g.reparamS2_bijective_fderiv Φ hg_reg
  have hExact' : Set.range G.core ∩ E '' whitneyModelOuterThickOpen =
      E '' {z ∈ whitneyModelOuterThickOpen | z 1=2-2*(z 0)^2 ∧ z 3=0} := by
    rw [show G=g.reparamS2 Φ from rfl,AnnularCInfFramedSphere.reparamS2_range_core]
    exact hExact
  have hSouth : G.core southPoleS2∉E '' whitneyModelOuterThickOpen := by
    rw [show G.core southPoleS2=g.core (Φ.toHomeomorph southPoleS2) from rfl,hΦ]
    exact homit
  obtain ⟨qNeg,qPos,hqNeg,hqPos,hsgn0,hsgn1⟩ :=
    step3_liftedModelArchSigns_annular orient E hE hbij hinj G hGinj hGreg hExact' hSouth hm hR
  have hs (q : SphereS2) (B : Euc 2→M) (y : Euc 2)
      (hpt : B y=G.core q) :
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G q) B (sphereLocalCoord4D q) y =
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g (Φ.toHomeomorph q)) B
        (sphereLocalCoord4D (Φ.toHomeomorph q)) y := by
    have hp₀ : B y=annularSphereLocalCoreMap4D G q (sphereLocalCoord4D q) := by
      rw [annularSphereLocalCoreMap4D_apply_coord];exact hpt
    have hp₁ : B y=annularSphereLocalCoreMap4D g (Φ.toHomeomorph q)
        (sphereLocalCoord4D (Φ.toHomeomorph q)) := by
      rw [annularSphereLocalCoreMap4D_apply_coord];exact hpt
    calc
      _ = manifoldTransverseSign4D orient B (annularSphereLocalCoreMap4D G q) y
          (sphereLocalCoord4D q) := manifoldTransverseSign4D_swap_s3b orient hp₀
      _ = manifoldTransverseSign4D orient B (annularSphereLocalCoreMap4D g (Φ.toHomeomorph q)) y
          (sphereLocalCoord4D (Φ.toHomeomorph q)) :=
        manifoldTransverseSign4D_annular_reparamS2_right orient B g Φ y q hpt
      _ = _ := (manifoldTransverseSign4D_swap_s3b orient hp₁).symm
  have hNeg : (E ∘ sphereLocalCoreMap4D L wNeg) (sphereLocalCoord4D wNeg)=G.core qNeg := by
    rw [Function.comp_apply,sphereLocalCoreMap4D_apply_coord,hqNeg]
    exact congrArg E (thinSuperEllipsoidArchNegPt_core_eq hm (by norm_num) (by norm_num))
  have hPos : (E ∘ sphereLocalCoreMap4D L wPos) (sphereLocalCoord4D wPos)=G.core qPos := by
    rw [Function.comp_apply,sphereLocalCoreMap4D_apply_coord,hqPos]
    exact congrArg E (thinSuperEllipsoidArchPosPt_core_eq hm (by norm_num) (by norm_num))
  rw [hs qNeg _ _ hNeg] at hsgn0 hsgn1
  rw [hs qPos _ _ hPos] at hsgn1
  exact ⟨Φ.toHomeomorph qNeg,Φ.toHomeomorph qPos,hqNeg,hqPos,hsgn0,hsgn1⟩

end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  (orient : SmoothOrientation4D M) {r : M→HalfLine} {δ_det : ControlRadius}
  {ι₁ ι₂ χ : Type} {belt : ι₁→AnnularCInfFramedSphere M ∅}
  {att : ι₂→AnnularCInfFramedSphere M ∅} {perm : ι₁≃ι₂} {p : ι₁→M}
  {pairX : χ→ι₁} {pairY : χ→ι₂}
  (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι₁ ι₂ χ belt att perm p pairX pairY)
  (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)

/-- Strengthen the canonical prepared input by producing the two actual
opposite signed intersections with the attaching sphere. -/
theorem canonical_preparedNeckInput_of_discs_oriented
    (I : Step3PreparedNeckInput5D orient C S_big)
    (hφ_small_det : ∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (C.φ l '' whitneyModelOuterThickOpen))
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (ha_inj : ∀ i,Injective (att i).core)
    (ha_reg : ∀ (i:ι₂) (w:SphereS2) (v:ClosedD2),Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((att i).framing (w,v)) ∘ annularSphereLocalFramedMap4D (att i) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (omitted : ι₂→SphereS2)
    (homit : ∀ k,(att (pairY k)).core (omitted (pairY k))∉C.φ k '' whitneyModelOuterThickOpen) :
    ∃ I' : Step3PreparedNeckInput5D orient C S_big,
      I'.discCInf=I.discCInf ∧
      (∀ k (w : SphereS2) (v : ClosedD2), (I'.L k).framing (w,v) ∈ C.K_W →
        (I'.L k).framing (w,v) ∈ Set.range (att (pairY k)).core) ∧
      (∀ k, ∃ (u₀ : ClosedD2) (w₀ : SphereS2), w₀.1 2=0 ∧
        (∀ (u : ClosedD2) (w : SphereS2), (I'.discCInf k).core u = (I'.L k).core w ↔ u=u₀ ∧ w=w₀) ∧
        manifoldTransverseSign4D orient (discCoreMap4D (I'.discCInf k))
          (annularSphereLocalCoreMap4D (I'.L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0) ∧
      ∃ (a b : SphereS2) (R : ℝ),
        1 < R ∧ R < 1+1/4096 ∧ a.1 0=0 ∧ b.1 0=0 ∧ a.1 1=b.1 1 ∧ a.1 2= -b.1 2 ∧ 0<a.1 2 ∧
        (∀ k, (I'.L k).core a = C.φ k (archSheet4D (WithLp.toLp 2 ![(0:ℝ),-R]))) ∧
        (∀ k, (I'.L k).core b = C.φ k (archSheet4D (WithLp.toLp 2 ![(0:ℝ),R]))) ∧
        (∀ k (w : SphereS2), (I'.L k).core w ∈ Set.range (att (pairY k)).core ↔ w=a ∨ w=b) ∧
        ∀ k, ∃ qN qS : SphereS2,
          (att (pairY k)).core qN=(I'.L k).core a ∧
          (att (pairY k)).core qS=(I'.L k).core b ∧
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qN)
            (annularSphereLocalCoreMap4D (I'.L k) a) (sphereLocalCoord4D qN) (sphereLocalCoord4D a) ≠ 0 ∧
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qN)
            (annularSphereLocalCoreMap4D (I'.L k) a) (sphereLocalCoord4D qN) (sphereLocalCoord4D a) =
          -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qS)
            (annularSphereLocalCoreMap4D (I'.L k) b) (sphereLocalCoord4D qS) (sphereLocalCoord4D b) := by
  obtain ⟨L,H,hbig,hthick,hsmall,hinj,hbij,hmid,hbdy,hpw,hdiag,hoff,hH,hKW,
    a,b,R,hRlo,hRhi,ha0,hb0,hy,hz,hpos,hpa,hpb,harch,m,hm,Lraw,hR,hRa,hRb,hL,hLraw⟩ :=
    liftThinSuperEllipsoidAnnular_modelCertificate_4d orient C hφ_small_det S_big hSbig_colCore
      I.discCInf I.disc_avoid_big I.disc_core_ext I.disc_core_col
  let I' : Step3PreparedNeckInput5D orient C S_big :=
    { I with
      L := L
      H_L := H
      L_sub_big := hbig
      L_sub_thick := hthick
      L_small := hsmall
      L_inj := hinj
      L_bij := hbij
      L_mid_KW := hmid
      L_disj_bdy := hbdy
      L_pw := hpw
      L_disc_diag := fun k => by
        obtain ⟨u,w,hz,hiff,hs⟩ := hdiag k
        exact ⟨u,w,by rw [hz,abs_zero];norm_num,hiff,hs⟩
      L_disc_off := hoff
      HL_bdy := hH }
  refine ⟨I',rfl,hKW,hdiag,a,b,R,hRlo,hRhi,ha0,hb0,hy,hz,hpos,hpa,hpb,harch,?_⟩
  intro k
  let g := att (pairY k)
  have hφinj : Set.InjOn (C.φ k) whitneyModelOuterThickOpen := fun x hx y hy he =>
    congrArg Subtype.val ((C.φ_open k).injective (show C.φ k (⟨x,hx⟩ : whitneyModelOuterThickOpen).1 =
      C.φ k (⟨y,hy⟩ : whitneyModelOuterThickOpen).1 from he))
  obtain ⟨qN,qS,hqN,hqS,hsgn0,hsgn1⟩ :=
    step3_liftedModelArchSigns_annular_omit orient (C.φ k) (C.φ_sm k) (C.φ_bij k)
      hφinj g (ha_inj _) (ha_reg _) (C.φ_A_thick k) (omitted (pairY k)) (homit k)
      hm (hR ▸ hRhi)
  have heN : g.core qN=(L k).core a := by rw [hpa,hR];exact hqN
  have heS : g.core qS=(L k).core b := by rw [hpb,hR];exact hqS
  have hs (q w : SphereS2) (he : g.core q=(L k).core w) :
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g q)
        (annularSphereLocalCoreMap4D (L k) w) (sphereLocalCoord4D q) (sphereLocalCoord4D w) =
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g q)
        (C.φ k ∘ sphereLocalCoreMap4D (thinSuperEllipsoidSphere4D m (1/4096) hm (by norm_num) (by norm_num))
          (rotZ90SphereS2 (rotX90SphereS2 w))) (sphereLocalCoord4D q)
        (sphereLocalCoord4D (rotZ90SphereS2 (rotX90SphereS2 w))) := by
    rw [hL k,manifoldTransverseSign4D_annular_rotX90_right orient (Lraw k).rotZ90 w
      (by rw [annularSphereLocalCoreMap4D_apply_coord];exact he.trans (congrArg (fun g => g.core w) (hL k))),
      manifoldTransverseSign4D_annular_rotZ90_right orient (Lraw k)]
    have heq : annularSphereLocalCoreMap4D (Lraw k) (rotZ90SphereS2 (rotX90SphereS2 w)) =
        C.φ k ∘ sphereLocalCoreMap4D
          (thinSuperEllipsoidSphere4D m (1/4096) hm (by norm_num) (by norm_num))
            (rotZ90SphereS2 (rotX90SphereS2 w)) := funext (hLraw k _)
    rw [heq]
  change g.core qN=(I'.L k).core a at heN
  change g.core qS=(I'.L k).core b at heS
  refine ⟨qN,qS,heN,heS,?_,?_⟩
  · change manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qN)
      (annularSphereLocalCoreMap4D (L k) a) _ _ ≠ 0
    rw [hs qN a heN,hRa];exact hsgn0
  · change manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qN)
      (annularSphereLocalCoreMap4D (L k) a) _ _ =
      -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qS)
      (annularSphereLocalCoreMap4D (L k) b) _ _
    rw [hs qN a heN,hs qS b heS,hRa,hRb];exact hsgn1

end
#print axioms step3_liftedModelArchSigns_annular_omit
#print axioms canonical_preparedNeckInput_of_discs_oriented
end Poincare4DModern.Outer
