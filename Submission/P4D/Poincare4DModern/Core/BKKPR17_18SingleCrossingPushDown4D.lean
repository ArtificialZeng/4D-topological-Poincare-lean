import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AmbientTransv4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The single-crossing push-down calculation for the flat fiber arc-slide.
The target sheet is held fixed as a chosen set; the diffeomorphism is
applied only to the moving sheet. It cannot fix the target pointwise,
since its purpose is to slide a point of the target along its zero axis. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

/-- If the target sheet in a slide's support lies on the zero-normal
axis, and the moving sheet has precisely one zero-axis crossing there,
sliding the crossing along the axis to a point *outside* the target
removes exactly that crossing. No other crossing is created or lost.
This argument uses the full normal-coordinate preservation of the
ambient diffeomorphism, not just the motion of the distinguished point.
The diffeomorphism fixes all protected points in `Z` and leaves the
control set `N` invariant in the forward direction. -/
theorem exists_singleCrossing_pushDown_of_flatArc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_open : IsOpen W) (hFW_open : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {γ : ℝ → Euc2} (hγ_cd : ContDiff ℝ ∞ γ)
    (hγ_inj : Function.Injective γ) (hγ_imm : ∀ t : ℝ, deriv γ t ≠ 0)
    {r_in r_out : ℝ} (hrin : 0 < r_in) (hrio : r_in < r_out)
    (hγW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out →
      euc2ProdToEuc4 (γ t,w) ∈ W)
    {U_arc : Set Euc2} (hUarc_open : IsOpen U_arc) (hγU : γ '' Icc (0 : ℝ) 1 ⊆ U_arc)
    (A T Z N : Set M) :
    let L := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
    let Q := F '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0}
    let p := F (euc2ProdToEuc4 (γ 0,0))
    let q := F (euc2ProdToEuc4 (γ 1,0))
    p ∈ A ∩ T → T ∩ L ⊆ Q → A ∩ L ∩ Q ⊆ {p} → q ∉ T →
    Disjoint L Z → L ⊆ N →
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ L, Φ x = x) ∧
      (∀ x ∈ Z, Φ x = x) ∧
      MapsTo Φ N N ∧
      Φ p = q ∧
      (∀ w : Euc2, ‖w‖ ≤ r_in → Φ (F (euc2ProdToEuc4 (γ 0,w))) = F (euc2ProdToEuc4 (γ 1,w))) ∧
      (Φ '' A) ∩ T = (A ∩ T) \ {p} := by
  intro L Q p q hp hTQ hAone hqout hLZ hLN
  obtain ⟨Φ,hΦout,hΦpres,hΦshift⟩ := exists_flat_fiber_arc_slide_diffeo
    hW_open hFW_open hF_cd hinv_cd hleft hright hγ_cd hγ_inj hγ_imm hrin hrio hγW hUarc_open hγU
  have hrout : 0 < r_out := hrin.trans hrio
  have hpL : p ∈ L := by
    refine ⟨euc2ProdToEuc4 (γ 0,0),⟨hγW 0 (by simp) 0 (by simpa using hrout.le),?_,?_⟩,rfl⟩
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact hγU ⟨0,by simp,rfl⟩
    · simpa only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero] using hrout
  have hΦp : Φ p = q := hΦshift 0 (by simpa using hrin.le)
  have hΦ_L : MapsTo Φ L L := by
    intro a ha
    by_contra hout
    have he : Φ a = a := Φ.injective (hΦout (Φ a) hout)
    exact hout (he.symm ▸ ha)
  have hΦ_Z : ∀ x ∈ Z, Φ x = x := fun x hx =>
    hΦout x fun hxL => Set.disjoint_left.mp hLZ hxL hx
  have hΦ_N : MapsTo Φ N N := by
    intro x hx
    by_cases hxL : x ∈ L
    · exact hLN (hΦ_L hxL)
    · rw [hΦout x hxL]
      exact hx
  have hinjF : InjOn F W := by
    intro z hz z' hz' heq
    rw [← hleft z hz,← hleft z' hz',heq]
  have hΦ_preQ {a : M} (ha : a ∈ L) (hΦa : Φ a ∈ Q) : a ∈ Q := by
    rcases ha with ⟨z,⟨hzW,_,_⟩,rfl⟩
    rcases hΦa with ⟨z₀,⟨hz₀W,hw₀⟩,heq⟩
    obtain ⟨z',hz'W,he,hcoord⟩ := hΦpres z hzW
    have hez : z' = z₀ := hinjF hz'W hz₀W (he.symm.trans heq.symm)
    rw [hez] at hcoord
    exact ⟨z,⟨hzW,hcoord.symm.trans hw₀⟩,rfl⟩
  refine ⟨Φ,hΦout,hΦ_Z,hΦ_N,hΦp,hΦshift,?_⟩
  ext y
  constructor
  · rintro ⟨⟨a,haA,rfl⟩,hyT⟩
    by_cases haL : a ∈ L
    · have hyL : Φ a ∈ L := hΦ_L haL
      have haQ : a ∈ Q := hΦ_preQ haL (hTQ ⟨hyT,hyL⟩)
      have hap : a = p := mem_singleton_iff.mp (hAone ⟨⟨haA,haL⟩,haQ⟩)
      have hyq : Φ a = q := by rw [hap,hΦp]
      exact False.elim (hqout (hyq ▸ hyT))
    · have he : Φ a = a := hΦout a haL
      refine ⟨⟨he.symm ▸ haA,hyT⟩,?_⟩
      intro hpa
      have hp_eq : Φ a = p := mem_singleton_iff.mp hpa
      exact haL (by rw [← he,hp_eq]; exact hpL)
  · rintro ⟨⟨hyA,hyT⟩,hynot⟩
    have hyL : y ∉ L := fun hL => hynot (hAone ⟨⟨hyA,hL⟩,hTQ ⟨hyT,hL⟩⟩)
    exact ⟨⟨y,hyA,hΦout y hyL⟩,hyT⟩

/-- The actual smooth cap obtained by applying a diffeomorphism relative
its attaching boundary. Both its core and full framed image are exactly
the transported images; the cap's original boundary type is retained. -/
theorem SmoothCap4D.mapDiffeoRel_image_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (Φ : SmoothDiffeo4D M) (hK : Disjoint (Φ '' range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, Φ (b.map p) = b.map p) :
    let C' := C.mapDiffeoRel Φ hK hfix
    range C'.disc.framing = Φ '' range C.disc.framing ∧
    range C'.disc.core = Φ '' range C.disc.core := by
  intro C'
  constructor
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨C.disc.framing x,⟨x,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨C.disc.core x,⟨x,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_singleCrossing_pushDown_of_flatArc
#print axioms Poincare4DModern.Core.SmoothCap4D.mapDiffeoRel_image_eq
