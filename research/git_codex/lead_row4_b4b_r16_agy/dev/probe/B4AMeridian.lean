import B4AStatements
import R34CylinderSphere
import ProductLoopDead
import Poincare4D.FiniteOuterTorusTwist

/-!
# LEAD-R16-AGY-B4B, module 3: local chart targets, meridian nullity, and propagation
Freezes `SimplePointChartsTarget`, `DualPointChartsTarget`, `DoublePointChartsTarget`, and proves
`nullhomotopic_of_circle_null`, `dual_kills_base`, `nullNbhd_of_chart_point`, `simplePoint_nullNbhd`.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.Row4Design.B4A
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 Poincare4D.Row4Design
open Poincare4D.ActualLowSpinePi1Proof Poincare4D.CoreReembedding

/-- The union of the moved cores inside `Complement Q`. -/
def movedUnion {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) : Set (Complement Q) :=
  ⋃ a : PortIndex Q 1, range (M.core a)
/-- Finite set of double-point preimages of `M.core a`. -/
def doublePoints {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) (a : PortIndex Q 1) :
    Set Plane := range (M.crossings a).first ∪ range (M.crossings a).second
theorem finite_doublePoints {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) (a : PortIndex Q 1) :
    (doublePoints M a).Finite := (Set.finite_range _).union (Set.finite_range _)
theorem dual_second_not_double {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (a : PortIndex Q 1) : (M.geometric a).second ∉ doublePoints M a := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · have hinc : M.dual a (M.geometric a).first = M.core a ((M.crossings a).second i) :=
      ((M.geometric a).transverse.incidence).trans (by rw [← hi]; exact ((M.crossings a).transverse i).incidence)
    exact (M.crossings a).distinct i (hi.trans (((M.geometric a).unique _ _).mp hinc).2.symm)
  · have hinc : M.dual a (M.geometric a).first = M.core a ((M.crossings a).first i) :=
      ((M.geometric a).transverse.incidence).trans (by rw [← hi]; exact ((M.crossings a).transverse i).incidence.symm)
    exact (M.crossings a).distinct i ((((M.geometric a).unique _ _).mp hinc).2.trans hi.symm)
/-- An open product-ball chart in `Complement Q` straightening `movedUnion M` to `(Z₁ × B₂) ∪ (B₁ × Z₂)`. -/
structure ProductChart {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) where
  r₁ : ℝ
  r₂ : ℝ
  hr₁ : 0 < r₁
  hr₂ : 0 < r₂
  Z₁ : Set Plane
  Z₂ : Set Plane
  Φ : ↥(ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₂) → Complement Q
  emb : IsOpenEmbedding Φ
  core : ∀ k, Φ k ∈ movedUnion M ↔ k.1.1 ∈ Z₁ ∨ k.1.2 ∈ Z₂

/-- Frozen local-chart leaf 1: simple-point product chart (`Z₁ = ∅, Z₂ = {0}`) off `physicalBoundary Q 2`. -/
def SimplePointChartsTarget : Prop :=
  ∀ {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E), MovedCoresOffBoundary M →
    ∀ (a : PortIndex Q 1) {z₀ : Plane}, z₀ ∉ doublePoints M a →
    ∀ (U : Set (Complement Q)), IsOpen U → M.core a z₀ ∈ U →
      ∃ C : ProductChart M, C.Z₁ = ∅ ∧ C.Z₂ = {0} ∧
        C.Φ ⟨(0, 0), mem_ball_self C.hr₁, mem_ball_self C.hr₂⟩ = M.core a z₀ ∧ range C.Φ ⊆ U ∧
        ∀ u (hu : u ∈ ball (0 : Plane) C.r₁),
          ∃ z ∉ doublePoints M a, C.Φ ⟨(u, 0), hu, mem_ball_self C.hr₂⟩ = M.core a z

/-- Frozen local-chart leaf 2: geometric-dual transverse product chart off `physicalBoundary Q 2`. -/
def DualPointChartsTarget : Prop :=
  ∀ {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E), MovedCoresOffBoundary M →
    ∀ (a : PortIndex Q 1),
      ∃ (C : ProductChart M) (r_d : ℝ) (hr_d : 0 < r_d) (hr_lt : r_d < C.r₂)
        (patch : C(closedBall (0 : Plane) r_d, CylinderSphere)),
        C.Z₁ = ∅ ∧ C.Z₂ = {0} ∧
        C.Φ ⟨(0, 0), mem_ball_self C.hr₁, mem_ball_self C.hr₂⟩ = M.core a (M.geometric a).second ∧
        Function.Injective patch ∧
        patch ⟨0, mem_closedBall_self hr_d.le⟩ = (M.geometric a).first ∧
        ∀ v : closedBall (0 : Plane) r_d,
          M.dual a (patch v) = C.Φ ⟨(0, v.val), mem_ball_self C.hr₁,
            Metric.closedBall_subset_ball hr_lt v.property⟩

/-- Frozen local-chart leaf 3: normal-crossing double-point product chart (`Z₁ = {0}, Z₂ = {0}`) off `physicalBoundary Q 2`. -/
def DoublePointChartsTarget : Prop :=
  ∀ {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E), MovedCoresOffBoundary M →
    ∀ (a : PortIndex Q 1) (i : Fin (M.crossings a).count) (U : Set (Complement Q)),
      IsOpen U → M.core a ((M.crossings a).first i) ∈ U →
      ∃ C : ProductChart M, C.Z₁ = {0} ∧ C.Z₂ = {0} ∧
        C.Φ ⟨(0, 0), mem_ball_self C.hr₁, mem_ball_self C.hr₂⟩ = M.core a ((M.crossings a).first i) ∧
        range C.Φ ⊆ U ∧
        (∀ u (hu : u ∈ ball (0 : Plane) C.r₁), u ≠ 0 →
          ∃ z ∉ doublePoints M a, C.Φ ⟨(u, 0), hu, mem_ball_self C.hr₂⟩ = M.core a z) ∧
        (∀ v (hv : v ∈ ball (0 : Plane) C.r₂), v ≠ 0 →
          ∃ z ∉ doublePoints M a, C.Φ ⟨(0, v), mem_ball_self C.hr₁, hv⟩ = M.core a z)

/-- An open neighborhood `V` of `x` in `Complement Q` whose complement inclusion into `(movedUnion M)ᶜ` is nullhomotopic. -/
def NullNbhd {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) (x : Complement Q) : Prop :=
  ∃ V : Set (Complement Q), IsOpen V ∧ x ∈ V ∧
    (⟨fun y : ↥(V \ movedUnion M) => ⟨y.val, y.2.2⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(↥(V \ movedUnion M), ↥(movedUnion M)ᶜ)).Nullhomotopic

private def sphereToCircle (s : sphere (0 : Plane) 1) : Circle :=
  ⟨s.val, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp s.property)⟩

/-- If one normal circle in a simple-point `ProductChart` is nullhomotopic in `(movedUnion M)ᶜ`,
then the entire punctured chart inclusion `range C.Φ \ movedUnion M ↪ (movedUnion M)ᶜ` is nullhomotopic. -/
theorem nullhomotopic_of_circle_null {Q : LevelTree} {E : Row3Geometry Q} {M : MovedCores E}
    (C : ProductChart M) (hZ1 : C.Z₁ = ∅) (hZ2 : C.Z₂ = {0})
    (u₀ : Plane) (hu₀ : u₀ ∈ ball (0 : Plane) C.r₁) (r : ℝ) (hr0 : 0 < r) (hr2 : r < C.r₂)
    (hcirc : (⟨fun s : sphere (0 : Plane) 1 =>
      ⟨C.Φ ⟨(u₀, r • (s : Plane)), hu₀, by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp s.2, mul_one]
        exact hr2⟩,
      fun hc => by
        rcases (C.core _).mp hc with h1 | h2
        · rw [hZ1] at h1; exact h1
        · rw [hZ2] at h2
          exact smul_ne_zero hr0.ne' (fun hs => by
            have := mem_sphere_zero_iff_norm.mp s.2; rw [hs, norm_zero] at this; exact zero_ne_one this) h2⟩,
      by exact (C.emb.continuous.comp ((continuous_const.prodMk (continuous_subtype_val.const_smul r)).subtype_mk _)).subtype_mk _⟩ :
        C(sphere (0 : Plane) 1, ↥(movedUnion M)ᶜ)).Nullhomotopic) :
    (⟨fun y : ↥(range C.Φ \ movedUnion M) => ⟨y.val, y.2.2⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(↥(range C.Φ \ movedUnion M), ↥(movedUnion M)ᶜ)).Nullhomotopic := by
  let S : Set Plane := ball (0 : Plane) C.r₂ \ {0}
  let h : C(↥S, ↥(movedUnion M)ᶜ) :=
    ⟨fun v => ⟨C.Φ ⟨(u₀, v.val), hu₀, v.2.1⟩, fun hc => by
        rcases (C.core _).mp hc with h1 | h2
        · rw [hZ1] at h1; exact h1
        · rw [hZ2] at h2; exact v.2.2 h2⟩,
      (C.emb.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  have hh_null : h.Nullhomotopic :=
    nullhomotopic_punctured (S := S) hr0 hr2 (fun _ hw => ⟨hw.2, mem_ball_zero_iff.mp hw.1⟩)
      (fun _ hw0 hwr => ⟨mem_ball_zero_iff.mpr hwr, hw0⟩) h _ hcirc (fun _ _ => rfl)
  let e := C.emb.isEmbedding.toHomeomorph
  let toProd : C(↥(range C.Φ \ movedUnion M), ↥(ball (0 : Plane) C.r₁) × ↥S) :=
    ⟨fun y =>
      let k := e.symm ⟨y.val, y.2.1⟩
      (⟨k.1.1, k.2.1⟩, ⟨k.1.2, k.2.2, fun hk2 => by
        have hmem : C.Φ k ∈ movedUnion M := (C.core k).mpr (Or.inr (hZ2 ▸ hk2))
        have hval : C.Φ k = y.val := congrArg Subtype.val (e.apply_symm_apply ⟨y.val, y.2.1⟩)
        exact y.2.2 (hval ▸ hmem)⟩),
      by
        have hk : Continuous fun y : ↥(range C.Φ \ movedUnion M) => e.symm ⟨y.val, y.2.1⟩ :=
          e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
        exact ((continuous_fst.comp (continuous_subtype_val.comp hk)).subtype_mk _).prodMk
          ((continuous_snd.comp (continuous_subtype_val.comp hk)).subtype_mk _)⟩
  let fP : C(↥(ball (0 : Plane) C.r₁) × ↥S, ↥(movedUnion M)ᶜ) :=
    ⟨fun p => ⟨C.Φ ⟨(p.1.val, p.2.val), p.1.2, p.2.2.1⟩, fun hc => by
        rcases (C.core _).mp hc with h1 | h2
        · rw [hZ1] at h1; exact h1
        · rw [hZ2] at h2; exact p.2.2.2 h2⟩,
      (C.emb.continuous.comp (((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)).subtype_mk _⟩
  have hconv : ∀ (t : I) (u : ↥(ball (0 : Plane) C.r₁)),
      (1 - (t : ℝ)) • u.val + (t : ℝ) • u₀ ∈ ball (0 : Plane) C.r₁ := fun t u =>
    convex_ball (0 : Plane) C.r₁ u.2 hu₀ (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
  let H : ContinuousMap.Homotopy fP (h.comp ⟨Prod.snd, continuous_snd⟩) :=
    { toFun := fun q =>
        fP (⟨(1 - (q.1 : ℝ)) • q.2.1.val + (q.1 : ℝ) • u₀, hconv q.1 q.2.1⟩, q.2.2)
      continuous_toFun := by
        refine fP.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp continuous_snd))
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
      map_zero_left := fun p => by
        apply Subtype.ext; dsimp [fP]; congr 1; apply Subtype.ext; apply Prod.ext
        · change (1 - (0 : ℝ)) • p.1.val + (0 : ℝ) • u₀ = p.1.val; simp
        · rfl
      map_one_left := fun p => by
        apply Subtype.ext; dsimp [fP, h]; congr 1; apply Subtype.ext; apply Prod.ext
        · change (1 - (1 : ℝ)) • p.1.val + (1 : ℝ) • u₀ = u₀; simp
        · rfl }
  have hfP_null : fP.Nullhomotopic := by
    obtain ⟨c, hc⟩ := hh_null.comp_left (⟨Prod.snd, continuous_snd⟩ : C(↥(ball (0 : Plane) C.r₁) × ↥S, ↥S))
    exact ⟨c, ContinuousMap.Homotopic.trans ⟨H⟩ hc⟩
  have hfac : (⟨fun y : ↥(range C.Φ \ movedUnion M) => ⟨y.val, y.2.2⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(↥(range C.Φ \ movedUnion M), ↥(movedUnion M)ᶜ)) =
      fP.comp toProd := by
    apply ContinuousMap.ext; intro y; apply Subtype.ext
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨y.val, y.2.1⟩)).symm
  rw [hfac]; exact hfP_null.comp_left toProd

/-- At the geometric-dual intersection point `b₀`, `M.dual a` supplies a `NullNbhd`. -/
theorem dual_kills_base (hdual : DualPointChartsTarget) {Q : LevelTree} {E : Row3Geometry Q}
    (M : MovedCores E) (hoff : MovedCoresOffBoundary M) (a : PortIndex Q 1) :
    NullNbhd M (M.core a (M.geometric a).second) := by
  obtain ⟨C, r_d, hr_d, hr_lt, patch, hZ1, hZ2, h0, hσ_inj, hσ_0, hσ_eq⟩ := hdual M hoff a
  let eCyl := cylinderSphereHomeomorph
  let f_sph : C(GeometricDualMeridian.Sphere, Complement Q) :=
    (M.dual a).comp ⟨eCyl.symm, eCyl.symm.continuous⟩
  let σ_sph : C(GeometricDualMeridian.Disk r_d, GeometricDualMeridian.Sphere) :=
    (⟨eCyl, eCyl.continuous⟩ : C(CylinderSphere, GeometricDualMeridian.Sphere)).comp patch
  have hσ_sph_inj : Function.Injective σ_sph := eCyl.injective.comp hσ_inj
  have hhit : ∀ x : GeometricDualMeridian.Sphere,
      f_sph x ∈ movedUnion M ↔ x = σ_sph (GeometricDualMeridian.diskCenter hr_d) := by
    intro x; constructor
    · intro hx
      obtain ⟨b, z, hz⟩ := mem_iUnion.mp hx
      have hba : b = a := by
        by_contra hne
        exact disjoint_left.mp (M.dual_other a b (Ne.symm hne)) ⟨eCyl.symm x, rfl⟩ ⟨z, hz⟩
      subst b
      have huniq := ((M.geometric a).unique (eCyl.symm x) z).mp hz.symm
      exact (eCyl.apply_symm_apply x).symm.trans (congrArg eCyl (huniq.1.trans hσ_0.symm))
    · rintro rfl
      have hval : f_sph (σ_sph (GeometricDualMeridian.diskCenter hr_d)) = M.dual a (M.geometric a).first := by
        change M.dual a (eCyl.symm (eCyl (patch ⟨0, _⟩))) = _; rw [eCyl.symm_apply_apply, hσ_0]
      rw [hval, (M.geometric a).transverse.incidence]; exact mem_iUnion.mpr ⟨a, _, rfl⟩
  have hmer := GeometricDualMeridian.normalMeridian_free_nullhomotopic hr_d (movedUnion M) f_sph σ_sph hσ_sph_inj hhit
  let toLoop : C(sphere (0 : Plane) 1, DifferentialGeometry.Topology.loopCircle) :=
    (⟨FiniteOuterTorusTwist.phaseCoordinate.symm, FiniteOuterTorusTwist.phaseCoordinate.symm.continuous⟩ :
        C(Circle, DifferentialGeometry.Topology.loopCircle)).comp
      ⟨sphereToCircle, continuous_subtype_val.subtype_mk _⟩
  let circ : C(sphere (0 : Plane) 1, ↥(movedUnion M)ᶜ) :=
    ⟨fun s =>
      ⟨C.Φ ⟨(0, r_d • (s : Plane)), mem_ball_self C.hr₁, by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr_d.le, mem_sphere_zero_iff_norm.mp s.2, mul_one]
        exact hr_lt⟩,
      fun hc => by
        rcases (C.core _).mp hc with h1 | h2
        · rw [hZ1] at h1; exact h1
        · rw [hZ2] at h2
          exact smul_ne_zero hr_d.ne' (fun hs => by
            have := mem_sphere_zero_iff_norm.mp s.2; rw [hs, norm_zero] at this; exact zero_ne_one this) h2⟩,
      by exact (C.emb.continuous.comp ((continuous_const.prodMk (continuous_subtype_val.const_smul r_d)).subtype_mk _)).subtype_mk _⟩
  have hcirc : circ.Nullhomotopic := by
    have heq : (GeometricDualMeridian.normalMeridian hr_d (movedUnion M) f_sph σ_sph hσ_sph_inj hhit).comp toLoop = circ := by
      apply ContinuousMap.ext; intro s; apply Subtype.ext
      change (M.dual a (eCyl.symm (eCyl (patch (GeometricDualMeridian.boundaryPoint hr_d (toLoop s))))) : Complement Q) = _
      rw [eCyl.symm_apply_apply, hσ_eq]
      congr 1; apply Subtype.ext; apply Prod.ext
      · rfl
      · change (r_d : ℂ) * (FiniteOuterTorusTwist.phaseCoordinate
          (FiniteOuterTorusTwist.phaseCoordinate.symm (sphereToCircle s)) : ℂ) = r_d • (s : ℂ)
        rw [Homeomorph.apply_symm_apply, Complex.real_smul]; rfl
    rw [← heq]; exact hmer.comp_left toLoop
  refine ⟨range C.Φ, C.emb.isOpen_range, ⟨⟨(0, 0), mem_ball_self C.hr₁, mem_ball_self C.hr₂⟩, h0⟩,
    nullhomotopic_of_circle_null C hZ1 hZ2 0 (mem_ball_self C.hr₁) r_d hr_d hr_lt hcirc⟩

/-- If one core point of a simple-point `ProductChart` has `NullNbhd`, the entire chart is a `NullNbhd`. -/
theorem nullNbhd_of_chart_point {Q : LevelTree} {E : Row3Geometry Q} {M : MovedCores E}
    (C : ProductChart M) (hZ1 : C.Z₁ = ∅) (hZ2 : C.Z₂ = {0})
    (u₀ : Plane) (hu₀ : u₀ ∈ ball (0 : Plane) C.r₁)
    (hnull : NullNbhd M (C.Φ ⟨(u₀, 0), hu₀, mem_ball_self C.hr₂⟩)) :
    (⟨fun y : ↥(range C.Φ \ movedUnion M) => ⟨y.val, y.2.2⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(↥(range C.Φ \ movedUnion M), ↥(movedUnion M)ᶜ)).Nullhomotopic := by
  obtain ⟨V, hVo, hxV, hVnull⟩ := hnull
  let slice : C(ball (0 : Plane) C.r₂, Complement Q) :=
    ⟨fun v => C.Φ ⟨(u₀, v.val), hu₀, v.2⟩,
      C.emb.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.mp (hVo.preimage slice.continuous) ⟨0, mem_ball_self C.hr₂⟩ hxV
  let r := min (C.r₂ / 2) (ε / 2)
  have hr0 : 0 < r := lt_min (half_pos C.hr₂) (half_pos hε)
  have hr2 : r < C.r₂ := (min_le_left _ _).trans_lt (half_lt_self C.hr₂)
  have hrε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  apply nullhomotopic_of_circle_null C hZ1 hZ2 u₀ hu₀ r hr0 hr2
  let circV : C(sphere (0 : Plane) 1, ↥(V \ movedUnion M)) :=
    ⟨fun s =>
      let v : ball (0 : Plane) C.r₂ := ⟨r • (s : Plane), by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp s.2, mul_one]
        exact hr2⟩
      ⟨slice v, hε_ball (by
        rw [mem_ball, Subtype.dist_eq, dist_zero_right]
        change ‖r • (s : Plane)‖ < ε
        rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp s.2, mul_one]; exact hrε),
      fun hc => by
        rcases (C.core _).mp hc with h1 | h2
        · rw [hZ1] at h1; exact h1
        · rw [hZ2] at h2
          exact smul_ne_zero hr0.ne' (fun hs => by
            have := mem_sphere_zero_iff_norm.mp s.2; rw [hs, norm_zero] at this; exact zero_ne_one this) h2⟩,
      by exact (slice.continuous.comp ((continuous_subtype_val.const_smul r).subtype_mk _)).subtype_mk _⟩
  exact hVnull.comp_left circV

/-- Every simple point of `M.core a` admits a `NullNbhd` (clopen propagation on `Plane \ doublePoints M a`). -/
theorem simplePoint_nullNbhd (hsimp : SimplePointChartsTarget) (hdual : DualPointChartsTarget)
    {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) (hoff : MovedCoresOffBoundary M)
    (a : PortIndex Q 1) {z : Plane} (hz : z ∉ doublePoints M a) : NullNbhd M (M.core a z) := by
  have hrank : 1 < Module.rank ℝ Plane := by rw [Complex.rank_real_complex]; norm_num
  have hpc : IsPathConnected (doublePoints M a)ᶜ :=
    (finite_doublePoints M a).countable.isPathConnected_compl_of_one_lt_rank hrank
  have : PathConnectedSpace ↥(doublePoints M a)ᶜ := isPathConnected_iff_pathConnectedSpace.mp hpc
  let S : Set ↥(doublePoints M a)ᶜ := {w | NullNbhd M (M.core a w.val)}
  have hSne : S.Nonempty := ⟨⟨(M.geometric a).second, dual_second_not_double M a⟩, dual_kills_base hdual M hoff a⟩
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro w ⟨V, hVo, hwV, hVnull⟩
    exact Filter.mem_of_superset ((hVo.preimage ((M.core a).continuous.comp continuous_subtype_val)).mem_nhds hwV)
      (fun _ hw' => ⟨V, hVo, hw', hVnull⟩)
  have hScl : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro w hw
    obtain ⟨C, hZ1, hZ2, h0, -, -⟩ := hsimp M hoff a w.property univ isOpen_univ trivial
    have hpre : IsOpen ((M.core a ∘ Subtype.val) ⁻¹' range C.Φ : Set ↥(doublePoints M a)ᶜ) :=
      C.emb.isOpen_range.preimage ((M.core a).continuous.comp continuous_subtype_val)
    refine Filter.mem_of_superset (hpre.mem_nhds ⟨⟨(0, 0), mem_ball_self C.hr₁, mem_ball_self C.hr₂⟩, h0⟩) ?_
    intro w' ⟨k, hk⟩ hw'S
    have hk2 : k.1.2 = 0 := by
      rcases (C.core k).mp (hk ▸ mem_iUnion.mpr ⟨a, w'.val, rfl⟩) with h1 | h2
      · rw [hZ1] at h1; exact False.elim h1
      · rw [hZ2] at h2; exact h2
    have hkeq : C.Φ ⟨(k.1.1, 0), k.2.1, mem_ball_self C.hr₂⟩ = M.core a w'.val := by
      rw [show (⟨(k.1.1, 0), k.2.1, mem_ball_self C.hr₂⟩ : _) = k from Subtype.ext (Prod.ext rfl hk2.symm), hk]; rfl
    exact hw ⟨range C.Φ, C.emb.isOpen_range, ⟨⟨(0, 0), mem_ball_self C.hr₁, mem_ball_self C.hr₂⟩, h0⟩,
      nullNbhd_of_chart_point C hZ1 hZ2 k.1.1 k.2.1 (hkeq ▸ hw'S)⟩
  have hmem : (⟨z, hz⟩ : ↥(doublePoints M a)ᶜ) ∈ S := (IsClopen.eq_univ ⟨hScl, hSopen⟩ hSne).symm ▸ mem_univ _
  exact hmem

end Poincare4D.Row4Design.B4A
