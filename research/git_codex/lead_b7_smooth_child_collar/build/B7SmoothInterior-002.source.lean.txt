import B7SmoothInteriorTarget

/-! The actual smooth and full-rank germ in the original positive child block. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped ContDiff Manifold
namespace Poincare4D.B7SmoothChild

open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open PlacementContractR3 (Stage SmoothStage GeometricTower)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead B7BBranch
open ThreeStageSmoothAtlas (blockSrc)

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}

local notation "T" => B7A.tree Q (seamPort s)
local notation "F" => B7A.into Q (seamPort s) m

/-- The depth is the deficit in the original outside base radius. -/
def childScale (n : ℕ) (h lam : ℝ) (z : ℂ) : ℝ :=
  ρ h lam (FiniteKinkPorts.outerRadius n - ‖z‖)

private theorem childScale_smoothAt (n : ℕ) (h lam : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (childScale n h lam) z :=
  (profile_smooth h lam).contDiffAt.comp z
    (contDiffAt_const.sub (contDiffAt_id.norm ℂ hz))

/-- An explicit local diffeomorphism of the child model, with reciprocal normal scaling.
Its domain is the whole open set where the base norm is smooth. -/
def childDiffeo (n : ℕ) (h lam : ℝ) (hp : 0 < lam) (hl : lam < 1) :
    PartialDiffeomorph 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) Ambient Ambient ∞ where
  toFun := radial (childScale n h lam)
  invFun := radial (fun z => (childScale n h lam z)⁻¹)
  source := {p | p.1 ≠ 0}
  target := {p | p.1 ≠ 0}
  map_source' := fun _ hq => hq
  map_target' := fun _ hq => hq
  left_inv' := fun p _ => radial_leftInverse (fun z => (profile_pos hp hl _).ne') p
  right_inv' := fun p _ => radial_rightInverse (fun z => (profile_pos hp hl _).ne') p
  open_source := isOpen_ne_fun continuous_fst continuous_const
  open_target := isOpen_ne_fun continuous_fst continuous_const
  contMDiffOn_toFun := by
    intro p hp'
    exact (radial_smoothAt (childScale_smoothAt n h lam hp')).contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun := by
    intro p hp'
    exact (radial_smoothAt ((childScale_smoothAt n h lam hp').inv
      (profile_pos hp hl _).ne')).contMDiffAt.contMDiffWithinAt

private theorem delta_lt_outerRadius (s : SeamIndex Q (m + 1)) :
    s.delta < FiniteKinkPorts.outerRadius s.count := by
  have hd := ExplicitFiniteGeneratorTubes.radius_lt_width (Q.sign s.d s.parent) s.port
  have hw : BoundaryPeriodicFamily.width ≤ BoundaryPeriodicLocal.gap / 2 :=
    min_le_left _ _
  have hn : (0 : ℝ) ≤ s.count := Nat.cast_nonneg _
  change s.delta < _
  norm_num [BoundaryPeriodicLocal.gap, GlobalSelfPlumbing.portRadius,
    GlobalSelfPlumbing.normalRadius] at hw
  unfold FiniteKinkPorts.outerRadius
  exact (show s.delta < BoundaryPeriodicFamily.width from hd).trans_le (by linarith)

private theorem base_radius_pos (C : SeamCollar B s) {q : ℂ × ℂ}
    (hq : q ∈ seamModel s.delta C.ε) :
    0 < FiniteKinkPorts.outerRadius s.count - q.1.im := by
  have hlt : |q.1.im| < C.ε := hq.1
  linarith [le_abs_self q.1.im, C.ε_lt, delta_lt_outerRadius s]

theorem radius_read (C : SeamCollar B s) {q : ℂ × ℂ}
    (hq : q ∈ seamModel s.delta C.ε) :
    FiniteKinkPorts.outerRadius s.count - ‖(childCoord s.count s.twist s.delta q).1‖ = q.1.im := by
  have he : ‖eArg q.1.re‖ = 1 := Circle.norm_coe _
  change FiniteKinkPorts.outerRadius s.count -
    ‖(FiniteKinkPorts.outerRadius s.count - q.1.im) • eArg q.1.re‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (base_radius_pos C hq), he, mul_one]
  ring

private theorem child_base_ne (C : SeamCollar B s) {q : ℂ × ℂ}
    (hq : q ∈ seamModel s.delta C.ε) : (childCoord s.count s.twist s.delta q).1 ≠ 0 := by
  intro hz
  have he := radius_read C hq
  rw [hz, norm_zero, sub_zero] at he
  linarith [base_radius_pos C hq]

theorem childDiffeo_coord (C : SeamCollar B s) (hp : 0 < lam) (hl : lam < 1) {q : ℂ × ℂ}
    (hq : q ∈ seamModel s.delta C.ε) :
    childDiffeo s.count h lam hp hl (childCoord s.count s.twist s.delta q) =
      childCoord s.count s.twist s.delta (normal h lam q) := by
  change radial (childScale s.count h lam) (childCoord s.count s.twist s.delta q) = _
  refine Prod.ext rfl ?_
  simp only [radial, childScale, radius_read C hq]
  change ρ h lam q.1.im • (eArg q.1.re ^ s.twist * ((GlobalSelfPlumbing.normalRadius / s.delta) • q.2)) =
    eArg q.1.re ^ s.twist * ((GlobalSelfPlumbing.normalRadius / s.delta) • (ρ h lam q.1.im • q.2))
  rw [← mul_smul_comm, smul_comm (GlobalSelfPlumbing.normalRadius / s.delta)]

private theorem normal_mem_positive_model (C : SeamCollar B s) (hp : 0 < lam) (hl : lam < 1)
    {q : ℂ × ℂ} (hq : q ∈ seamModel s.delta C.ε) (hn : ‖q.2‖ < s.delta) :
    normal h lam q ∈ seamModel s.delta C.ε ∧ ‖(normal h lam q).2‖ < s.delta := by
  have hs : ‖(normal h lam q).2‖ ≤ ‖q.2‖ := by
    change ‖ρ h lam q.1.im • q.2‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (profile_pos hp hl _)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (profile_bounds hp hl q.1.im).2.2 (norm_nonneg q.2)
  exact ⟨⟨hq.1, hs.trans_lt hq.2.1, Or.inr (hs.trans hn.le)⟩, hs.trans_lt hn⟩

/-- Any positive-depth strict-normal lift has an open neighborhood of actual points
with lifts satisfying the same inequalities. The window is centered at that lift. -/
private theorem positive_model_nhds (C : SeamCollar B s) {q : ℂ × ℂ}
    (hq : q ∈ seamModel s.delta C.ε) (ht : 0 < q.1.im) (hn : ‖q.2‖ < s.delta) :
    C.Γ '' (seamModel s.delta C.ε ∩ {p | 0 < p.1.im ∧ ‖p.2‖ < s.delta}) ∈ 𝓝 (C.Γ q) := by
  let W := seamModel s.delta C.ε ∩ phaseWindow q.1.re
  let V : Set W := {p | 0 < (p.val.1).im ∧ ‖p.val.2‖ < s.delta}
  have hqW : q ∈ W := ⟨hq, by change |q.1.re - q.1.re| < 1 / 4; norm_num⟩
  have ho : IsOpen V :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp
      (continuous_fst.comp continuous_subtype_val))).inter
      (isOpen_lt ((continuous_snd.comp continuous_subtype_val).norm) continuous_const)
  apply mem_of_superset ((C.emb q.1.re).isOpenMap _ ho |>.mem_nhds
    (show C.Γ q ∈ (fun p : W => C.Γ p) '' V from ⟨⟨q, hqW⟩, ⟨ht, hn⟩, rfl⟩))
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨r.val, ⟨r.property.1, hr⟩, rfl⟩

/-- The smooth sibling has an actual smooth, full-rank germ at every positive-depth
strict-normal point of the original collar, in particular at its interior cutoff. -/
theorem canonical_interior_smooth (C : SeamCollar B s) (hs : s.d = 0)
    (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1)
    (G : GeometricTower Q (m + 1)) (S : SmoothStage T m)
    (q : ℂ × ℂ) (hq : q ∈ seamModel s.delta C.ε) (ht : 0 < q.1.im) (hn : ‖q.2‖ < s.delta)
    (x : Stage T m) (hx : F x = C.Γ q) :
    letI := S.charts
    letI := G.smoothStage.charts
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (canonical C hh hhε hp hl hs) x ∧
      Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (canonical C hh hhε hp hl hs) x) := by
  obtain ⟨d, hd, w⟩ := s
  change d = 0 at hs
  subst d
  let s : SeamIndex Q (m + 1) := ⟨0, hd, w⟩
  let a := seamPort s
  let T' := B7A.tree Q a
  let _ := S.charts
  let _ := G.smoothStage.charts
  let K := canonical C hh hhε hp hl (show s.d = 0 from rfl)
  change ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ K x ∧
    Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) K x)
  let i : Option (FiniteKinkPorts.Label s.count) := none
  let j : Option (FiniteKinkPorts.Label (T'.kinkCount 0 (rootVertex T'))) := none
  obtain ⟨φ, hφs, hφ⟩ := S.block_charts 0 (Nat.zero_le m) (rootVertex T') j
  obtain ⟨ψ, hψs, hψ⟩ := G.smoothStage.block_charts 1 s.hd w i
  have hv : B7A.vertex Q a 0 (rootVertex T') = w :=
    (B7A.root_vertex Q a).trans ((Q.children 0).symm_apply_apply w)
  have hsame : blockSrc j = blockSrc i :=
    congrArg (fun v : Vertex Q 1 => blockSrc (none : Option (FiniteKinkPorts.Label (Q.kinkCount 1 v)))) hv
  have hshift (v₁ v₂ : Vertex Q 1) (he : v₁ = v₂) (p : Ambient)
      (h₁ : p ∈ blockSrc (none : Option (FiniteKinkPorts.Label (Q.kinkCount 1 v₁))))
      (h₂ : p ∈ blockSrc (none : Option (FiniteKinkPorts.Label (Q.kinkCount 1 v₂)))) :
      stageBlockMap Q (m + 1) 1 s.hd v₁ none ⟨p, h₁⟩ =
        stageBlockMap Q (m + 1) 1 s.hd v₂ none ⟨p, h₂⟩ := by
    subst v₂
    rfl
  have hinto (p : Ambient) (hps : p ∈ blockSrc i) :
      B7A.into Q a m (φ p) = ψ p := by
    have hps' : p ∈ blockSrc j := hsame.symm ▸ hps
    rw [hφ p hps', hψ p hps, B7A.into_block]
    exact hshift _ _ hv p hps' hps
  let D := childDiffeo s.count h lam hp hl
  let χ := (φ.symm.trans D).trans ψ
  let U := C.Γ '' (seamModel s.delta C.ε ∩ {p | 0 < p.1.im ∧ ‖p.2‖ < s.delta})
  have hU : U ∈ 𝓝 (B7A.into Q a m x) := by
    rw [hx]
    exact positive_model_nhds C hq ht hn
  have hnear : ∀ᶠ y in 𝓝 x, B7A.into Q a m y ∈ U :=
    (B7A.into Q a m).continuous.continuousAt.preimage_mem_nhds hU
  have hpoint (y : Stage T' m) (hy : B7A.into Q a m y ∈ U) :
      y ∈ χ.source ∧ K y = χ y := by
    obtain ⟨r, ⟨hr, hr₀, hrn⟩, he⟩ := hy
    let p := childCoord s.count s.twist s.delta r
    obtain ⟨hrc, hΓ⟩ := C.child_interior r hr hr₀ hrn
    have hΓ' : C.Γ r = ψ p := hΓ.trans (hψ p hrc).symm
    have hpy : φ p = y :=
      (B7A.into_embedding Q a m).injective ((hinto p hrc).trans (hΓ'.symm.trans he))
    have hφp : p ∈ φ.source := hφs.symm ▸ (hsame.symm ▸ hrc)
    have hyφ : y ∈ φ.target := hpy ▸ φ.map_source hφp
    have hyInv : φ.symm y = p := hpy ▸ φ.left_inv hφp
    have hpD : p ∈ D.source := child_base_ne C hr
    have hdEq : D p = childCoord s.count s.twist s.delta (normal h lam r) :=
      childDiffeo_coord C hp hl hr
    obtain ⟨hr', hn'⟩ := normal_mem_positive_model C hp hl hr hrn
    obtain ⟨hrc', hΓ''⟩ := C.child_interior (normal h lam r) hr' hr₀ hn'
    have hpψ : D p ∈ ψ.source := hψs.symm ▸ (hdEq.symm ▸ hrc')
    refine ⟨?_, ?_⟩
    · change (y ∈ φ.target ∧ φ.symm y ∈ D.source) ∧ D (φ.symm y) ∈ ψ.source
      rw [hyInv]
      exact ⟨⟨hyφ, hpD⟩, hpψ⟩
    · change paste C (h := h) (lam := lam) (B7A.into Q a m y) = ψ (D (φ.symm y))
      rw [← he, paste_positive_model C hh hhε hp hl hr hr₀ hrn.le, hyInv, hdEq]
      exact hΓ''.trans (hψ _ hrc').symm
  have hxχ := (hpoint x hnear.self_of_nhds).1
  have heq : (K : Stage T' m → Stage Q (m + 1)) =ᶠ[𝓝 x] χ :=
    hnear.mono fun y hy => (hpoint y hy).2
  have hlocal : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ χ x :=
    ⟨χ, hxχ, Set.eqOn_refl _ _⟩
  refine ⟨hlocal.contMDiffAt.congr_of_eventuallyEq heq, ?_⟩
  rw [heq.mfderiv_eq]
  exact (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective

/-- The cutoff points themselves have an original source preimage, are fixed, and
have a smooth, full-rank germ on a neighborhood in that source. -/
theorem canonical_cutoff_smooth (C : SeamCollar B s) (hs : s.d = 0)
    (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1)
    (G : GeometricTower Q (m + 1)) (S : SmoothStage T m)
    (q : ℂ × ℂ) (ht : q.1.im = h) (hn : ‖q.2‖ < s.delta) :
    letI := S.charts
    letI := G.smoothStage.charts
    ∃ x : Stage T m, F x = C.Γ q ∧ canonical C hh hhε hp hl hs x = C.Γ q ∧
      ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (canonical C hh hhε hp hl hs) x ∧
      Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (canonical C hh hhε hp hl hs) x) := by
  let _ := S.charts
  let _ := G.smoothStage.charts
  have h₀ : 0 < q.1.im := ht ▸ hh
  have hq : q ∈ SeamCompression.strip s.delta h := ⟨h₀.le, ht.le, hn.le⟩
  have hm := strip_subset_seamModel C hhε hq
  have hy : C.Γ q ∈ range F := by
    rw [B7A.into_range]
    exact closedStripImage_subset_branch C hs hhε ⟨q, hq, rfl⟩
  obtain ⟨x, hx⟩ := hy
  refine ⟨x, hx, ?_, canonical_interior_smooth C hs hh hhε hp hl G S q hm h₀ hn x hx⟩
  rw [canonical_outside C hh hhε hp hl hs x ?_, hx]
  rw [hx, gamma_mem_collarBelow_iff C h hm, ht]
  exact lt_irrefl h

end Poincare4D.B7SmoothChild
