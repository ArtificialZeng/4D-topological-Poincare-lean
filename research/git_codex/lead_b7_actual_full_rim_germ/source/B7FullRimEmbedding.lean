import B7FullRimPaste

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open Set Topology Function
namespace Poincare4D.B7FullRim

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead SSRimCharts B7RimGerm
open SSLeafCrossing (crossingSrc crossingSrc_model crossingPatch)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}

def hostWindow (C : SeamCollar B s) (τ θ : ℝ) : Set (Stage Q m) :=
  (crossingPatch C τ).amb.source ∩ (crossingPatch C τ).amb ⁻¹' polarTarget θ

theorem hostWindow_open (C : SeamCollar B s) (τ θ : ℝ) : IsOpen (hostWindow C τ θ) :=
  (crossingPatch C τ).amb.continuousOn.isOpen_inter_preimage
    (crossingPatch C τ).amb.open_source (polarTarget_open θ)

theorem hostWindow_eq_image (C : SeamCollar B s) (τ θ : ℝ) :
    hostWindow C τ θ = C.Γ '' (crossingSrc C τ ∩ polarTarget θ) := by
  let A := crossingPatch C τ
  ext y
  change y ∈ A.amb.source ∩ A.amb ⁻¹' polarTarget θ ↔ _
  constructor
  · rintro ⟨hy,hslit⟩
    rw [AmbientPatch.amb_source] at hy
    obtain ⟨q,rfl⟩ := hy
    change A.amb (A.map q) ∈ polarTarget θ at hslit
    rw [AmbientPatch.amb_apply] at hslit
    exact ⟨q.val,⟨q.property,hslit⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    let z : A.src := ⟨q,hq.1⟩
    change A.map z ∈ A.amb.source ∩ A.amb ⁻¹' polarTarget θ
    constructor
    · rw [AmbientPatch.amb_source]
      exact mem_range_self z
    · change A.amb (A.map z) ∈ polarTarget θ
      rw [AmbientPatch.amb_apply]
      exact hq.2

/-- The image of the source window is the intersection of the full image
with the corresponding open window in the old host. -/
theorem fullMap_mem_hostWindow_iff (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (hc : c ≠ 0) (x : fullDomain C' C r c) :
    fullMap C' C r c hc x ∈ hostWindow C τ θ ↔ x.val ∈ sourceDomain C' C τ θ r c := by
  rw [hostWindow_eq_image]
  constructor
  · rintro ⟨q,hq,hy⟩
    obtain ⟨p,hp,hpx⟩ := admissible_representative C' C r c x
    have hpΓ := fullMap_rep C' C r c hc x hp hpx
    have hΓ : C.Γ (out s'.delta r c p) = C.Γ q := hpΓ.symm.trans hy.symm
    obtain ⟨hn,_,j,hj⟩ := C.inj (out s'.delta r c p) (out_in_model C' C r c hp)
      q (crossingSrc_model C τ hq.1).1 hΓ
    have hphase : shift j p ∈ phaseWindow τ := by
      change |(shift j p).1.re - τ| < 1 / 4
      have hrel : (shift j p).1.re = q.1.re := by
        rw [hj,out_phase]
        simp [shift]
      rw [hrel]
      exact hq.1.2.2
    have hscale : 0 < radius s'.delta r c p / ‖p.2‖ :=
      div_pos hp.2.2.1 (admissible_norm_pos C' C r c hp)
    have hslit : (shift j p).2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane := by
      have hs := hq.2
      change q.2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane at hs
      rw [hn] at hs
      change ((radius s'.delta r c p / ‖p.2‖) • p.2) * (Circle.exp (-θ) : ℂ) ∈
        Complex.slitPlane at hs
      rw [Complex.real_smul,mul_assoc] at hs
      exact SSRimCompat.slitPlane_of_pos_mul hscale hs
    have hwin := window_of_admissible C' C τ θ r c (admissible_shift C' C r c j hp) hphase hslit
    rwa [collar_shift C' hp.1,hpx] at hwin
  · intro hx
    let z : sourceDomain C' C τ θ r c := ⟨x.val,hx⟩
    have hp : targetModel C' C τ θ r c z ∈ polarTarget θ :=
      forward_mem_polarTarget z.property.2.1
    exact ⟨targetModel C' C τ θ r c z,⟨targetModel_mem C' C τ θ r c z,hp⟩,
      (fullMap_window C' C τ θ r c hc z x.property).symm⟩

/-- The single full-rim map has a continuous inverse on its entire image. -/
theorem fullMap_embedding (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hc : c ≠ 0) : IsEmbedding (fullMap C' C r c hc) := by
  let F := fullMap C' C r c hc
  let U := fullDomain C' C r c
  let E : U ≃ range F := Equiv.ofInjective F (fullMap_injective C' C r c hc)
  let D (p : ℝ × ℝ) : Set (range F) := Subtype.val ⁻¹' hostWindow C p.1 p.2
  have hOpen (p : ℝ × ℝ) : IsOpen (D p) :=
    (hostWindow_open C p.1 p.2).preimage continuous_subtype_val
  have read (y : range F) : F (E.symm y) = y.val :=
    congrArg Subtype.val (E.apply_symm_apply y)
  have hCover : (⋃ p, D p) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨⟨τ,θ⟩,h⟩ := mem_iUnion.mp (E.symm y).property
    have hy := (fullMap_mem_hostWindow_iff C' C τ θ r c hc (E.symm y)).mpr h
    change F (E.symm y) ∈ hostWindow C τ θ at hy
    rw [read] at hy
    exact mem_iUnion.mpr ⟨(τ,θ),hy⟩
  have hInverse (p : ℝ × ℝ) : ContinuousOn E.symm (D p) := by
    rcases p with ⟨τ,θ⟩
    let V := sourceDomain C' C τ θ r c
    let g := localMap C' C τ θ r c
    let e : V ≃ₜ range g := (localMap_embedding C' C τ θ r c hc).toHomeomorph
    let inc : V → U := inclusion (window_subset C' C τ θ r c)
    have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
    have hw (y : D (τ,θ)) : (E.symm y.val).val ∈ V := by
      apply (fullMap_mem_hostWindow_iff C' C τ θ r c hc (E.symm y.val)).mp
      change F (E.symm y.val) ∈ hostWindow C τ θ
      rw [read]
      exact y.property
    have hrg (y : D (τ,θ)) : y.val.val ∈ range g :=
      ⟨⟨(E.symm y.val).val,hw y⟩,
        (fullMap_window C' C τ θ r c hc ⟨(E.symm y.val).val,hw y⟩ (E.symm y.val).property).symm.trans
          (read y.val)⟩
    let f : D (τ,θ) → range g := fun y => ⟨y.val.val,hrg y⟩
    have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (hinc.comp (e.symm.continuous.comp hf)).congr
    intro y
    apply fullMap_injective C' C r c hc
    calc
      F (inc (e.symm (f y))) = g (e.symm (f y)) :=
        fullMap_window C' C τ θ r c hc _ _
      _ = y.val.val := congrArg Subtype.val (e.apply_symm_apply (f y))
      _ = F (E.symm y.val) := (read y.val).symm
  let H : U ≃ₜ range F :=
    { toEquiv := E
      continuous_toFun := F.continuous.subtype_mk _
      continuous_invFun := continuous_of_continuousOn_iUnion_of_isOpen hInverse hOpen hCover }
  exact IsEmbedding.subtypeVal.comp H.isEmbedding

end Poincare4D.B7FullRim
