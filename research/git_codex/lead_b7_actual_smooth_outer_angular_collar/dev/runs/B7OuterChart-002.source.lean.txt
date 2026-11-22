import B7OuterActual

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Filter
open scoped ContDiff Manifold
namespace Poincare4D.B7OuterCollar

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open B7Thinning B7RetainedScale
open B7AngularRepair (Rooms)

abbrev CylinderCoords := (ℝ × ℂ) × ℝ

def verticalFormula (ρ : ℝ × ℂ → ℝ) (p : CylinderCoords) : CylinderCoords :=
  (p.1,p.2 * ρ p.1)

def verticalInverse (ρ : ℝ × ℂ → ℝ) (p : CylinderCoords) : CylinderCoords :=
  (p.1,p.2 / ρ p.1)

theorem vertical_contDiffAt {ρ : ℝ × ℂ → ℝ} {p : CylinderCoords}
    (hρ : ContDiffAt ℝ ∞ ρ p.1) : ContDiffAt ℝ ∞ (verticalFormula ρ) p :=
  contDiffAt_fst.prodMk (contDiffAt_snd.mul (hρ.comp p contDiffAt_fst))

theorem vertical_contDiffOn {ρ : ℝ × ℂ → ℝ} {K : Set (ℝ × ℂ)}
    (hK : IsOpen K) (hρ : ContDiffOn ℝ ∞ ρ K) :
    ContDiffOn ℝ ∞ (verticalFormula ρ) (Prod.fst ⁻¹' K) :=
  fun _ hp => (vertical_contDiffAt (hρ.contDiffAt (hK.mem_nhds hp))).contDiffWithinAt

/-- The literal vertical coordinate map has a smooth inverse near every
point with a positive smooth scale, including when time is zero. -/
theorem vertical_rank {ρ : ℝ × ℂ → ℝ} {p : CylinderCoords}
    (hρ : ContDiffAt ℝ ∞ ρ p.1) (hp : 0 < ρ p.1) :
    Injective (fderiv ℝ (verticalFormula ρ) p) := by
  have hρ' : ContDiffAt ℝ ∞ ρ (verticalFormula ρ p).1 := hρ
  have hdiv : ContDiffAt ℝ ∞ (verticalInverse ρ) (verticalFormula ρ p) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.div (hρ'.comp _ contDiffAt_fst) hp.ne')
  have d := (hdiv.differentiableAt (by simp)).hasFDerivAt.comp p
    ((vertical_contDiffAt hρ).differentiableAt (by simp)).hasFDerivAt
  have he : (id : CylinderCoords → CylinderCoords) =ᶠ[𝓝 p]
      (verticalInverse ρ ∘ verticalFormula ρ) := by
    filter_upwards [continuousAt_const.eventually_lt (hρ.continuousAt.comp continuous_fst.continuousAt) hp]
      with q hq
    change 0 < ρ q.1 at hq
    change q = (q.1,(q.2 * ρ q.1) / ρ q.1)
    rw [mul_div_cancel_right₀ _ hq.ne']
  have hd := (d.congr_of_eventuallyEq he).unique (hasFDerivAt_id p)
  apply Function.LeftInverse.injective (g := fderiv ℝ (verticalInverse ρ) (verticalFormula ρ p))
  intro v
  have hv := congrArg (fun f : CylinderCoords →L[ℝ] CylinderCoords => f v) hd
  exact hv

/-- At positive cylinder height, smoothness of the vertical map
recovers smoothness of the scale by restricting to that fixed height. -/
theorem scale_contDiffAt_of_vertical {ρ : ℝ × ℂ → ℝ} {p : CylinderCoords}
    (ht : p.2 ≠ 0) (h : ContDiffAt ℝ ∞ (verticalFormula ρ) p) :
    ContDiffAt ℝ ∞ ρ p.1 := by
  have hf : ContDiffAt ℝ ∞ (fun b : ℝ × ℂ => (b,p.2)) p.1 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hv := ((h.comp p.1 hf).snd).div_const p.2
  have he : (fun b : ℝ × ℂ => (verticalFormula ρ (b,p.2)).2 / p.2) = ρ := by
    funext b
    change p.2 * ρ b / p.2 = ρ b
    rw [mul_comm,mul_div_cancel_right₀ _ ht]
  exact he ▸ hv

def nativeFormula (ρ : ℝ × ℂ → ℝ) (δ R ε e lam : ℝ) (p : CylinderCoords) : CylinderCoords :=
  verticalFormula ρ ((p.1.1,normal δ R ε e lam (p.2,p.1.2)),p.2)

theorem native_contDiffAt {ρ : ℝ × ℂ → ℝ} {δ R ε e lam : ℝ} {p : CylinderCoords}
    (hδ : 0 < δ) (hε : 0 < ε) (he : 0 < e) (hsep : δ + ε < R-e)
    (hρ : ContDiffAt ℝ ∞ ρ (p.1.1,normal δ R ε e lam (p.2,p.1.2))) :
    ContDiffAt ℝ ∞ (nativeFormula ρ δ R ε e lam) p := by
  have hz : ContDiffAt ℝ ∞ (fun p : CylinderCoords => p.1.2) p :=
    contDiffAt_snd.comp p contDiffAt_fst
  have hτ : ContDiffAt ℝ ∞ (fun p : CylinderCoords => p.1.1) p :=
    contDiffAt_fst.comp p contDiffAt_fst
  have hn := (normal_smooth hδ hε he hsep lam).contDiffAt.comp p (contDiffAt_snd.prodMk hz)
  exact (vertical_contDiffAt hρ).comp p ((hτ.prodMk hn).prodMk contDiffAt_snd)

theorem native_outer_eq_vertical (ρ : ℝ × ℂ → ℝ) {δ R ε e lam : ℝ} (p : CylinderCoords)
    (hδ : 0 < δ) (hR : δ < R) (hε : 0 < ε) (he : 0 < e)
    (hsep : δ + ε < R-e) (hp : R-e/2 ≤ ‖p.1.2‖) :
    nativeFormula ρ δ R ε e lam p = verticalFormula ρ p := by
  unfold nativeFormula
  rw [normal_identity hδ hR hε he hsep hp]

variable {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I)

/-- Transfer at the actual overlap, given smooth local reads of the original
cylinder in the chosen root and host atlases and a smooth read of its scale.
The source is the same root block and the target is the original host stage. -/
theorem overlap_contMDiffOn (G : GeometricTower Q 3) (k : RootPort Q)
    [ChartedSpace (EuclideanHalfSpace 4) (RootBlock Q)]
    [ChartedSpace (EuclideanHalfSpace 4) (Stage Q 3)]
    (U : Set (RootBlock Q)) (V : Set CylinderCoords) (K : Set (ℝ × ℂ))
    (coord : RootPositive Q → ℝ × ℂ)
    (read : RootBlock Q → CylinderCoords) (write : CylinderCoords → Stage Q 3)
    (ρ : ℝ × ℂ → ℝ)
    (hK : IsOpen K) (hρ : ContDiffOn ℝ ∞ ρ K)
    (sourceSmooth : ContMDiffOn (𝓡∂ 4) (𝓘(ℝ,CylinderCoords)) ∞ read U)
    (hostSmooth : ContMDiffOn (𝓘(ℝ,CylinderCoords)) (𝓡∂ 4) ∞ write V)
    (base : MapsTo (Prod.fst ∘ read) U K)
    (target : MapsTo (verticalFormula ρ ∘ read) U V)
    (sourceRead : ∀ x ∈ U, ∃ (p : RootPositive Q) (t : unitInterval),
      p ∈ identityRoom W k ∧ x = cylinderPoint G p t ∧
      read x = (coord p,t.val) ∧ ρ (coord p) = (replacement (rootRooms Q)).scale p)
    (hostRead : ∀ p ∈ identityRoom W k, ∀ t : unitInterval, (coord p,t.val) ∈ V →
      write (coord p,t.val) = rootIn Q (cylinderPoint G p t)) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (rootMap W G) U := by
  have hv : ContMDiffOn (𝓘(ℝ,CylinderCoords)) (𝓘(ℝ,CylinderCoords)) ∞
      (verticalFormula ρ) (Prod.fst ⁻¹' K) := (vertical_contDiffOn hK hρ).contMDiffOn
  apply (hostSmooth.comp (hv.comp sourceSmooth base) target).congr
  intro x hx
  obtain ⟨p,t,hp,hx',hr,hscale⟩ := sourceRead x hx
  have hw : (verticalFormula ρ ∘ read) x = (coord p,(newTime p t).val) := by
    rw [Function.comp_apply,hr,verticalFormula,hscale]
    change (coord p,t.val * (replacement (rootRooms Q)).scale p) =
      (coord p,(replacement (rootRooms Q)).scale p * t.val)
    rw [mul_comm]
  have hm : (coord p,(newTime p t).val) ∈ V := hw ▸ target hx
  rw [Function.comp_apply,hw,hostRead p hp (newTime p t) hm,hx',root_on_identityRoom W G k p t hp]

end Poincare4D.B7OuterCollar
