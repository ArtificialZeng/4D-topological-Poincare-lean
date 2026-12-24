import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CanonicalLift5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckPoleAlignment5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedNeckWitness5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Adapt the actual chosen Clifford models to north/south pole hit
coordinates, allowing an arbitrary polar cap shrink and an arbitrarily thin
closed normal framing, while preserving all prepared disc and sphere data. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

lemma exists_neckPoleStretch (δ : ℝ) (hδ : 0<δ) :
    ∃ Ψ : SmoothS2Diffeo, (∀ w, Ψ.toFun w=sphereLatStretch δ⁻¹ w) ∧
      Ψ.toHomeomorph northPoleS2=northPoleS2 ∧
      Ψ.toHomeomorph southPoleS2=southPoleS2 ∧
      (∀ w : SphereS2, w.1 2=0 ↔ (Ψ.toHomeomorph w).1 2=0) := by
  have hc := inv_pos.mpr hδ
  obtain ⟨Ψ,hΨ,_⟩ := exists_sphereLatStretchDiffeo hc
  refine ⟨Ψ,hΨ,?_,?_,?_⟩
  · apply Subtype.ext
    change Ψ.toFun northPoleS2.1=northPoleS2.1
    rw [hΨ]
    ext i;fin_cases i <;> simp [sphereLatStretch,northPoleS2,Real.sqrt_sq hδ.le,hδ.ne']
  · apply Subtype.ext
    change Ψ.toFun southPoleS2.1=southPoleS2.1
    rw [hΨ]
    ext i;fin_cases i <;> simp [sphereLatStretch,southPoleS2,Real.sqrt_sq hδ.le,hδ.ne']
  · intro w
    change w.1 2=0 ↔ (Ψ.toFun w.1) 2=0
    rw [hΨ]
    change w.1 2=0 ↔ δ⁻¹*w.1 2 / Real.sqrt (w.1 0^2+w.1 1^2+(δ⁻¹*w.1 2)^2)=0
    rw [div_eq_zero_iff,mul_eq_zero]
    simp [(Real.sqrt_pos.mpr (sphereLatStretch_rad_pos hc)).ne',hc.ne']

private lemma annular_shiftFrame_zero_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (L : AnnularCInfFramedSphere M K)
    (a : ℝ) (ha : 0<a) (hb : ‖(0 : Euc 2)‖+a≤1) :
    (L.shiftFrame 0 a ha hb).core=L.core := by
  ext w
  change L.framing (w,⟨0+a • 0,_⟩)=L.framing (w,⟨0,_⟩)
  congr 1; exact Prod.ext rfl (Subtype.ext (by simp))

private lemma annular_shiftFrame_zero_localCore_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (L : AnnularCInfFramedSphere M K)
    (a : ℝ) (ha : 0<a) (hb : ‖(0 : Euc 2)‖+a≤1) (w : SphereS2) :
    annularSphereLocalCoreMap4D (L.shiftFrame 0 a ha hb) w = annularSphereLocalCoreMap4D L w := by
  funext u
  change L.extMap (sphereLocalParam4D w u,0+a • 0)=L.extMap (sphereLocalParam4D w u,0)
  simp

section CanonicalPrepared
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  (orient : SmoothOrientation4D M) {r : M→HalfLine} {δ_det : ControlRadius}
  {ι₁ ι₂ χ : Type} {belt : ι₁→AnnularCInfFramedSphere M ∅}
  {att : ι₂→AnnularCInfFramedSphere M ∅} {perm : ι₁≃ι₂} {p : ι₁→M}
  {pairX : χ→ι₁} {pairY : χ→ι₂}
  (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι₁ ι₂ χ belt att perm p pairX pairY)
  (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)

/-- The actual canonical lifted model, retaining precisely the supplied
prepared Whitney discs and exposing both symmetric arch-hit parameters. -/
theorem canonical_preparedNeckInput_of_discs
    (I : Step3PreparedNeckInput5D orient C S_big)
    (hφ_small_det : ∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (C.φ l '' whitneyModelOuterThickOpen))
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar) :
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
        (∀ k (w : SphereS2), (I'.L k).core w ∈ Set.range (att (pairY k)).core ↔ w=a ∨ w=b) := by
  obtain ⟨L,H,hbig,hthick,hsmall,hinj,hbij,hmid,hbdy,hpw,hdiag,hoff,hH,hKW,harch⟩ :=
    liftThinSuperEllipsoidAnnular_canonical_4d orient C hφ_small_det S_big hSbig_colCore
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
  exact ⟨I',rfl,hKW,hdiag,harch⟩

/-- With the genuine symmetric arch hits, the prepared input can be aligned,
polar-stretched by any specified positive δ⁻¹, and then narrowed by any
normal width below a suitable positive bound. The full prepared data
including the transverse disc intersection are preserved. -/
theorem adapt_canonicalPreparedNeckInput
    (I : Step3PreparedNeckInput5D orient C S_big)
    (hKW : ∀ k (w : SphereS2) (v : ClosedD2), (I.L k).framing (w,v) ∈ C.K_W →
        (I.L k).framing (w,v) ∈ Set.range (att (pairY k)).core)
    (hdiag : ∀ k, ∃ (u₀ : ClosedD2) (w₀ : SphereS2), w₀.1 2=0 ∧
        (∀ (u : ClosedD2) (w : SphereS2), (I.discCInf k).core u = (I.L k).core w ↔ u=u₀ ∧ w=w₀) ∧
        manifoldTransverseSign4D orient (discCoreMap4D (I.discCInf k))
          (annularSphereLocalCoreMap4D (I.L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0)
    (a b : SphereS2) (ha0 : a.1 0=0) (hb0 : b.1 0=0)
    (hy : a.1 1=b.1 1) (hz : a.1 2= -b.1 2) (hpos : 0<a.1 2)
    (harch : ∀ k (w : SphereS2), (I.L k).core w ∈ Set.range (att (pairY k)).core ↔ w=a ∨ w=b)
    (d : χ→ℝ) (hd : ∀ k, 0<d k) :
    ∃ (Φ : SmoothS2Diffeo) (Ψ : χ→SmoothS2Diffeo) (η : χ→ℝ),
      Φ.toHomeomorph northPoleS2=a ∧ Φ.toHomeomorph southPoleS2=b ∧
      (∀ k w, (Ψ k).toFun w = sphereLatStretch (d k)⁻¹ w) ∧
      (∀ k, 0<η k) ∧
      ∀ (r₀ : χ→ℝ) (hr₀ : ∀ k, 0<r₀ k) (hrη : ∀ k, r₀ k≤η k) (hr₁ : ∀ k, r₀ k≤1),
        ∃ I' : Step3PreparedNeckInput5D orient C S_big,
          I'.discCInf=I.discCInf ∧
          (∀ k, I'.L k=(((I.L k).reparamS2 Φ).reparamS2 (Ψ k)).shiftFrame
            0 (r₀ k) (hr₀ k) (by simpa using hr₁ k)) ∧
          (∀ k, (I'.L k).core northPoleS2=(I.L k).core a ∧
            (I'.L k).core southPoleS2=(I.L k).core b) ∧
          (∀ k (w : SphereS2), (I'.L k).core w ∈ Set.range (att (pairY k)).core ↔
            w=northPoleS2 ∨ w=southPoleS2) := by
  classical
  obtain ⟨Φ,hΦN,hΦS,hΦeq⟩ := exists_mobiusAlignHitPair a b ha0 hb0 hy hz hpos
  have hΨex (k : χ) := exists_neckPoleStretch (d k) (hd k)
  choose Ψ hΨ hΨN hΨS hΨeq using hΨex
  let L₀ : χ→AnnularCInfFramedSphere M ∅ := fun k => ((I.L k).reparamS2 Φ).reparamS2 (Ψ k)
  let P : χ→SphereS2≃ₜSphereS2 := fun k => (Ψ k).toHomeomorph.trans Φ.toHomeomorph
  have hP_N (k : χ) : P k northPoleS2=a := by change Φ.toHomeomorph ((Ψ k).toHomeomorph northPoleS2)=a; rw [hΨN,hΦN]
  have hP_S (k : χ) : P k southPoleS2=b := by change Φ.toHomeomorph ((Ψ k).toHomeomorph southPoleS2)=b; rw [hΨS,hΦS]
  have hP_eq (k : χ) (w : SphereS2) : w.1 2=0 ↔ (P k w).1 2=0 :=
    (hΨeq k w).trans (hΦeq ((Ψ k).toHomeomorph w))
  have hL₀core (k : χ) (w : SphereS2) : (L₀ k).core w=(I.L k).core (P k w) := rfl
  have hL₀fr (k : χ) (w : SphereS2) (v : ClosedD2) : (L₀ k).framing (w,v)=(I.L k).framing (P k w,v) := rfl
  have hL₀arch (k : χ) (w : SphereS2) : (L₀ k).core w ∈ Set.range (att (pairY k)).core ↔
      w=northPoleS2 ∨ w=southPoleS2 := by
    rw [hL₀core,harch,←hP_N k,←hP_S k]
    simp only [(P k).injective.eq_iff]
  let B : Set SphereS2 := {w | |w.1 2|≤7/8}
  have hBc : IsCompact B := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc 3) 1)
    exact (isClosed_le (((EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).continuous.comp continuous_subtype_val).abs)
      continuous_const).isCompact
  have hcore (k : χ) : ∀ w∈B,(L₀ k).core w∉Set.range (att (pairY k)).core := by
    intro w hw hh
    rcases (hL₀arch k w).mp hh with rfl|rfl
    · norm_num [B,northPoleS2] at hw
    · norm_num [B,southPoleS2] at hw
  have hZ (k : χ) : IsClosed (Set.range (att (pairY k)).core) := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc 3) 1)
    exact (isCompact_range (att (pairY k)).core.continuous).isClosed
  have hηex (k : χ) := exists_annular_thin_width_of_compact_core (L₀ k) hBc (hZ k) (hcore k)
  choose η hη hthin using hηex
  refine ⟨Φ,Ψ,η,hΦN,hΦS,hΨ,hη,?_⟩
  intro r₀ hr₀ hrη hr₁
  have hb₁ (k : χ) : ‖(0:Euc 2)‖+r₀ k≤1 := by simpa using hr₁ k
  let L : χ→AnnularCInfFramedSphere M ∅ := fun k => (L₀ k).shiftFrame 0 (r₀ k) (hr₀ k) (hb₁ k)
  have hLcore (k : χ) : (L k).core=(L₀ k).core := annular_shiftFrame_zero_core_eq (L₀ k) _ _ _
  have hLrange (k : χ) : Set.range (L k).framing ⊆ Set.range (I.L k).framing := by
    refine ((L₀ k).shiftFrame_range_subset 0 (r₀ k) (hr₀ k) (hb₁ k)).trans ?_
    rw [show L₀ k=((I.L k).reparamS2 Φ).reparamS2 (Ψ k) from rfl,
      AnnularCInfFramedSphere.reparamS2_range_framing,AnnularCInfFramedSphere.reparamS2_range_framing]
  have hLcorerange (k : χ) : Set.range (L k).core=Set.range (I.L k).core := by
    rw [hLcore,show L₀ k=((I.L k).reparamS2 Φ).reparamS2 (Ψ k) from rfl,
      AnnularCInfFramedSphere.reparamS2_range_core,AnnularCInfFramedSphere.reparamS2_range_core]
  have hLmid : ∀ k (w : SphereS2) (v : ClosedD2), |w.1 2|≤7/8 → (L k).framing (w,v)∉C.K_W := by
    intro k w v hw hbad
    obtain ⟨⟨u,n⟩,he⟩ := hLrange k ⟨(w,v),rfl⟩
    have hbad' : (I.L k).framing (u,n)∈ C.K_W := he.symm ▸ hbad
    have hhit := he ▸ hKW k u n hbad'
    have hclean := hthin k (r₀ k) (hr₀ k) (hrη k) (hr₁ k) w hw v
    have hf_eq : (L k).framing (w,v) = (L₀ k).extMap (w.1,r₀ k • v.1) := by
      let v' : ClosedD2 := ⟨r₀ k • v.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hr₀ k)]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) (hr₀ k).le).trans (by simpa using hr₁ k))⟩
      have he' : (L k).framing (w,v)=(L₀ k).framing (w,v') := by
        change (L₀ k).framing (w,⟨0+r₀ k • v.1,_⟩)=(L₀ k).framing (w,v')
        congr 1; exact Prod.ext rfl (Subtype.ext (by simp [v']))
      rw [he',←(L₀ k).extMap_eq w v']
    exact hclean (hf_eq ▸ hhit)
  have hinj₀ (k : χ) : Function.Injective (L₀ k).framing := by
    intro x y hh
    have he : (P k x.1,x.2)=(P k y.1,y.2) := I.L_inj k hh
    injection he with hh₁ hh₂
    exact Prod.ext ((P k).injective hh₁) hh₂
  have hbij₀ (k : χ) := ((I.L k).reparamS2 Φ).reparamS2_bijective_fderiv (Ψ k)
    ((I.L k).reparamS2_bijective_fderiv Φ (I.L_bij k))
  have hHL (k : χ) : ∃ H : C(Metric.closedBall (0:Euc 3) 1,M),
      ∀ w : SphereS2,H ⟨w.1,mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩=(L k).core w := by
    obtain ⟨H₁,h₁⟩ := exists_ballExtension_reparamS2 Φ (I.H_L k) (I.HL_bdy k)
    obtain ⟨H₂,h₂⟩ := exists_ballExtension_reparamS2 (Ψ k) H₁ h₁
    refine ⟨H₂,fun w => ?_⟩
    rw [hLcore,hL₀core]
    exact h₂ w
  choose H hH using hHL
  have hnewdiag (k : χ) : ∃ (u₀ : ClosedD2) (w₀ : SphereS2), |w₀.1 2|<3/4 ∧
        (∀ (u : ClosedD2) (w : SphereS2), (I.discCInf k).core u = (L k).core w ↔ u=u₀ ∧ w=w₀) ∧
        manifoldTransverseSign4D orient (discCoreMap4D (I.discCInf k))
          (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0 := by
    obtain ⟨u₀,v₀,hvz,hiff,hsign⟩ := hdiag k
    let w₀ := (P k).symm v₀
    have hmap : P k w₀=v₀ := (P k).apply_symm_apply v₀
    have hwz : w₀.1 2=0 := (hP_eq k w₀).mpr (by rw [hmap];exact hvz)
    have hhit : discCoreMap4D (I.discCInf k) u₀.1=(I.L k).core v₀ := by
      calc discCoreMap4D (I.discCInf k) u₀.1=(I.discCInf k).core u₀ :=
            (I.discCInf k).extMap_eq (u₀,⟨0,mem_closedBall_self zero_le_one⟩)
        _=(I.L k).core v₀ := (hiff u₀ v₀).mpr ⟨rfl,rfl⟩
    refine ⟨u₀,w₀,by rw [hwz,abs_zero];norm_num,?_,?_⟩
    · intro u w
      rw [hLcore,hL₀core,hiff,←hmap]
      simp only [(P k).injective.eq_iff]
    · rw [show annularSphereLocalCoreMap4D (L k) w₀=annularSphereLocalCoreMap4D (L₀ k) w₀ from
          annular_shiftFrame_zero_localCore_eq (L₀ k) _ _ _ _]
      have hh₂ : discCoreMap4D (I.discCInf k) u₀.1 = ((I.L k).reparamS2 Φ).core ((Ψ k).toHomeomorph w₀) := by
        change discCoreMap4D (I.discCInf k) u₀.1=(I.L k).core (P k w₀)
        rw [hmap]; exact hhit
      have hh₁ : discCoreMap4D (I.discCInf k) u₀.1=(I.L k).core (Φ.toHomeomorph ((Ψ k).toHomeomorph w₀)) := hh₂
      rw [show L₀ k=((I.L k).reparamS2 Φ).reparamS2 (Ψ k) from rfl,
        manifoldTransverseSign4D_annular_reparamS2_right orient _ ((I.L k).reparamS2 Φ) (Ψ k) _ _ hh₂,
        manifoldTransverseSign4D_annular_reparamS2_right orient _ (I.L k) Φ _ _ hh₁]
      change manifoldTransverseSign4D orient (discCoreMap4D (I.discCInf k))
        (annularSphereLocalCoreMap4D (I.L k) (P k w₀)) u₀.1 (sphereLocalCoord4D (P k w₀))≠0
      rw [hmap]; exact hsign
  let I' : Step3PreparedNeckInput5D orient C S_big :=
    { I with
      L := L
      H_L := H
      L_sub_big := fun k => (hLrange k).trans (I.L_sub_big k)
      L_sub_thick := fun k => (hLrange k).trans (I.L_sub_thick k)
      L_small := fun k => (I.L_small k).mono (hLrange k)
      L_inj := fun k => (L₀ k).shiftFrame_framing_inj (hinj₀ k) _ _ _ _
      L_bij := fun k => (L₀ k).shiftFrame_bijective_fderiv (hbij₀ k) _ _ _ _
      L_mid_KW := hLmid
      L_disj_bdy := fun k l => (I.L_disj_bdy k l).mono_left (hLrange k)
      L_pw := fun k l hne => (I.L_pw hne).mono (hLrange k) (hLrange l)
      L_disc_diag := hnewdiag
      L_disc_off := fun k l hne => by rw [hLcorerange];exact I.L_disc_off k l hne
      HL_bdy := hH }
  refine ⟨I',rfl,fun _=>rfl,?_,?_⟩
  · intro k; change (L k).core northPoleS2=(I.L k).core a ∧ (L k).core southPoleS2=(I.L k).core b
    rw [hLcore,hL₀core,hL₀core,hP_N,hP_S]; exact ⟨rfl,rfl⟩
  · intro k w; change (L k).core w∈Set.range (att (pairY k)).core ↔ _
    rw [hLcore]; exact hL₀arch k w

end CanonicalPrepared

#print axioms canonical_preparedNeckInput_of_discs
#print axioms adapt_canonicalPreparedNeckInput

end Poincare4DModern.Outer
