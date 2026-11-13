import SBA5R3Halves
import SBA5R3ChildRaw
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R3
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage blockIn)
open SmoothStageLead
open SSLeafCarrier
variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (P : R2.Parent s)
include P

def rawChildChart (τ θ : ℝ) : SBase.Chart (T.sign (s.d+1) s.w) :=
  SBase.childChart (T.sign (s.d+1) s.w) (δ := s.delta) (ε := P.ε) (ExplicitFiniteGeneratorTubes.radius_pos (T.sign s.d s.parent) s.port)
    P.ε_pos (parent_width_small s P) τ θ

theorem rawChild_off (τ θ : ℝ) {x : SBase.Block (T.sign (s.d+1) s.w)}
    (hx : x ∈ (rawChildChart s P τ θ).source) :
    blockIn T m (s.d+1) s.hd s.w x ∉ seamLocus T m := by
  rw [rawChildChart,SBase.childChart_source] at hx
  obtain ⟨q,hq,rfl⟩ := hx
  exact R2.child_off_seams s (concreteHalves s P) hq.1.1 hq.1.2.1

theorem offChild_nonempty : Nonempty (BaseR2.offBlock T m (s.d+1) s.hd s.w) := by
  let u : SBase.sheetTarget s.delta P.ε 0 0 := Classical.choice
    (SBase.sheetTarget_nonempty (δ := s.delta) (ExplicitFiniteGeneratorTubes.radius_pos (T.sign s.d s.parent) s.port) P.ε_pos 0 0)
  have hu : u.val ∈ (rawChildChart s P 0 0).target := by
    rw [rawChildChart,SBase.childChart_target]
    exact u.property
  have hx := (rawChildChart s P 0 0).map_target hu
  exact ⟨⟨_,rawChild_off s P 0 0 hx⟩⟩

def liftedRawChild (τ θ : ℝ) : OpenPartialHomeomorph (Stage T m) H4 :=
  transport (BaseR2.offBlock T m (s.d+1) s.hd s.w) (offChild_nonempty s P)
    (offSeamMap T m (s.d+1) s.hd s.w) (isOpenEmbedding_offSeamMap T m (s.d+1) s.hd s.w)
    (rawChildChart s P τ θ)

theorem childChart_eq_transport (E : R2.CollarEmbedding s (concreteHalves s P)) (τ θ : ℝ) :
    R2.childChart s (concreteHalves s P) E τ θ ≈ liftedRawChild s P τ θ := by
  constructor
  · rw [R2.childChart_source,liftedRawChild,transport_source]
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hp : 0 < q.1.im := hq.1.2.1
      let r : BaseR2.offBlock T m (s.d+1) s.hd s.w :=
        ⟨SBase.childMap (T.sign (s.d+1) s.w) (δ := s.delta) (ExplicitFiniteGeneratorTubes.radius_pos (T.sign s.d s.parent) s.port) P.ε_pos (parent_width_small s P) q,
          R2.child_off_seams s (concreteHalves s P) hq.1.1 hp⟩
      refine ⟨r,?_,?_⟩
      · rw [rawChildChart,SBase.childChart_source]
        exact ⟨q,hq,rfl⟩
      · exact (R2.glued_child_nonneg s (concreteHalves s P) hq.1.1 hp.le
          (R2.model_child s (concreteHalves s P) hq.1.1 hp).2.2).symm
    · rintro ⟨r,hr,rfl⟩
      rw [rawChildChart,SBase.childChart_source] at hr
      obtain ⟨q,hq,hqr⟩ := hr
      refine ⟨q,hq,?_⟩
      rw [R2.glued,ite_eq_right (not_le_of_gt hq.1.2.1)]
      exact congrArg (blockIn T m (s.d+1) s.hd s.w) hqr
  · intro x hx
    rw [R2.childChart_source] at hx
    obtain ⟨q,hq,rfl⟩ := hx
    have hp : 0 < q.1.im := hq.1.2.1
    let r : BaseR2.offBlock T m (s.d+1) s.hd s.w :=
      ⟨SBase.childMap (T.sign (s.d+1) s.w) (δ := s.delta) (ExplicitFiniteGeneratorTubes.radius_pos (T.sign s.d s.parent) s.port) P.ε_pos (parent_width_small s P) q,
          R2.child_off_seams s (concreteHalves s P) hq.1.1 hp⟩
    have hΓ : R2.glued s (concreteHalves s P) q = offSeamMap T m (s.d+1) s.hd s.w r :=
      R2.glued_child_nonneg s (concreteHalves s P) hq.1.1 hp.le
        (R2.model_child s (concreteHalves s P) hq.1.1 hp).2.2
    have hv : liftedRawChild s P τ θ (R2.glued s (concreteHalves s P) q) = rawChildChart s P τ θ r.val := by
      rw [hΓ]
      exact transport_apply _ _ _ _ _ r
    apply Subtype.ext
    rw [R2.childChart_apply s (concreteHalves s P) E τ θ q hq,hv]
    exact (SBase.childChart_apply (T.sign (s.d+1) s.w) (δ := s.delta) (ExplicitFiniteGeneratorTubes.radius_pos (T.sign s.d s.parent) s.port)
      P.ε_pos (parent_width_small s P) τ θ q hq).symm

theorem child_compat_certified_base (hA1 : SBase.A1) (E : R2.CollarEmbedding s (concreteHalves s P))
    (τ θ : ℝ) (j : (baseOfA1Certified T m hA1).ι) :
    Compat (R2.childChart s (concreteHalves s P) E τ θ) ((baseOfA1Certified T m hA1).chart j) := by
  have hc := raw_transition_to_certified_base hA1 T m (s.d+1) s.hd s.w (rawChildChart s P τ θ)
    (offChild_nonempty s P)
    (raw_child_compat_certified hA1 T (s.d+1) s.w (δ := s.delta) (ε := P.ε) (ExplicitFiniteGeneratorTubes.radius_pos (T.sign s.d s.parent) s.port)
      P.ε_pos (parent_width_small s P) τ θ) j
  exact (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource hc
    (OpenPartialHomeomorph.EqOnSource.trans' (childChart_eq_transport s P E τ θ).symm' (refl _))
end Poincare4D.SBA5.R3
