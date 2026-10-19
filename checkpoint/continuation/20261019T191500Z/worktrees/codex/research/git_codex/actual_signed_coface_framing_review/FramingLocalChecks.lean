import ActualCofaceNonvacuity

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.ActualSignedCofaceFramingReview
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonDesignRealization.ArbitraryFinite (CompactHandle)
open CassonDesignRealization.ArbitraryTree (cap isClosedEmbedding_cap)
open ActualSignedRamifiedDesignBridge
open FiniteKinkPorts (outerRadius outerRadius_pos)

/-- Actual normal product disks under the unchanged cap. This theorem only
supplies embedded disks and disjointness, not unknotting or a linking number. -/
def actualFiber (s : Bool) (b : closedBall (0:ℂ) (outerRadius 0))
    (w : closedBall (0:ℂ) normalRadius) : CompactHandle 1 :=
  cap (fun _ : Fin 1 => s) 0 0 (b,w)

theorem isClosedEmbedding_actualFiber (s : Bool) (b : closedBall (0:ℂ) (outerRadius 0)) :
    IsClosedEmbedding (actualFiber s b) := by
  have hc : Continuous (actualFiber s b) :=
    (cap (fun _ : Fin 1 => s) 0 0).continuous.comp (continuous_const.prodMk continuous_id)
  apply hc.isClosedEmbedding
  intro w w' h
  have hp:=(isClosedEmbedding_cap (fun _ : Fin 1 => s) 0 0).injective h
  exact congrArg Prod.snd hp

theorem actualFibers_disjoint (s : Bool) (b b' : closedBall (0:ℂ) (outerRadius 0))
    (hb : b≠b') : Disjoint (range (actualFiber s b)) (range (actualFiber s b')) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨w,rfl⟩ ⟨w',heq⟩
  have hp:=(isClosedEmbedding_cap (fun _ : Fin 1 => s) 0 0).injective heq
  exact hb (congrArg Prod.fst hp).symm

/-- The original core/constant longitude is the boundary of precisely these
product disks, retaining the original normal-circle parameter. -/
theorem actualFiber_boundary (s : Bool) (a : Parameters) :
    actualFiber s (cofaceParam 0 a).1 (cofaceParam 0 a).2=actualCoface s a := rfl

def twistPhase (u : Real.Angle) : ℂ := (u.toCircle:ℂ)^2

theorem norm_twistPhase (u : Real.Angle) : ‖twistPhase u‖=1 := by
  simp [twistPhase,norm_pow,Circle.norm_coe]

def sourceDehnTwist2 : Parameters ≃ₜ Parameters where
  toFun a := (a.1,⟨twistPhase a.1*(a.2:ℂ),by
    rw [mem_closedBall_zero_iff,norm_mul,norm_twistPhase,one_mul]
    exact mem_closedBall_zero_iff.mp a.2.property⟩)
  invFun a := (a.1,⟨(twistPhase a.1)⁻¹*(a.2:ℂ),by
    rw [mem_closedBall_zero_iff,norm_mul,norm_inv,norm_twistPhase,inv_one,one_mul]
    exact mem_closedBall_zero_iff.mp a.2.property⟩)
  left_inv a := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (twistPhase a.1)⁻¹*(twistPhase a.1*(a.2:ℂ))=(a.2:ℂ)
      rw [←mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [norm_twistPhase]; norm_num)),one_mul]
  right_inv a := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change twistPhase a.1*((twistPhase a.1)⁻¹*(a.2:ℂ))=(a.2:ℂ)
      rw [←mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [norm_twistPhase]; norm_num)),one_mul]
  continuous_toFun := by
    have hp : Continuous (fun a : Parameters => twistPhase a.1) :=
      (((continuous_subtype_val.comp AddCircle.homeomorphCircle'.continuous).comp continuous_fst).pow 2)
    exact continuous_fst.prodMk ((hp.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  continuous_invFun := by
    have hp : Continuous (fun a : Parameters => twistPhase a.1) :=
      (((continuous_subtype_val.comp AddCircle.homeomorphCircle'.continuous).comp continuous_fst).pow 2)
    exact continuous_fst.prodMk (((hp.inv₀ (fun a => norm_ne_zero_iff.mp
      (by rw [norm_twistPhase]; norm_num))).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

theorem twistPhase_quarter : twistPhase ((Real.pi/2:ℝ):Real.Angle)=-1 := by
  simp [twistPhase]

/-- A θ-dependent degree-two fibre twist is not one of the four constant
orientation gauges allowed by the frozen CP2 contract. -/
theorem twist_not_constantGauge (rL rN : Bool) :
    (sourceDehnTwist2:Parameters→Parameters)≠parameterGauge rL rN := by
  intro heq
  let a : Parameters := (((Real.pi/2:ℝ):Real.Angle),⟨1,by norm_num⟩)
  have hv:=congrArg (fun f : Parameters→Parameters => ((f a).2:ℂ)) heq
  change twistPhase ((Real.pi/2:ℝ):Real.Angle)*1=
    (if rN then (starRingEnd ℂ) 1 else 1) at hv
  rw [twistPhase_quarter,mul_one] at hv
  cases rN <;> norm_num at hv

/-- The twist fixes the core parameter pointwise although it changes the
framing parameterization. This alone is not a statement about its linking. -/
theorem sourceDehnTwist2_core (u : Real.Angle) : sourceDehnTwist2 (u,⟨0,by simp⟩)=(u,⟨0,by simp⟩) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change twistPhase u*0=0
    simp

/-- Verify only the scalar oriented products of the normal/tangent vectors
stated in the audit, in coordinates (θ,Re w,Im w). No global intersection
exhaustiveness, differentiability or boundary-chain degree is inferred here. -/
def dot3 (x y : ℝ×ℝ×ℝ) : ℝ := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

theorem stated_tip_products (κ d : ℝ) :
    dot3 (0,-(1/4:ℝ),0) (0,-κ*d,0)=κ*d/4 ∧
    dot3 (0,0,(1/4:ℝ)) (0,0,κ*d)=κ*d/4 := by
  constructor <;> dsimp [dot3] <;> ring

theorem stated_tip_signs (κ d : ℝ) (hκ : 0<κ) (hd : 0<d) :
    0<dot3 (0,-(1/4:ℝ),0) (0,-κ*d,0) ∧
    0<dot3 (0,0,(1/4:ℝ)) (0,0,κ*d) := by
  rw [(stated_tip_products κ d).1,(stated_tip_products κ d).2]
  constructor <;> positivity

/-- Reparametrizing an entire source solid torus leaves its one-stage image
unchanged. This does not assert equality of any recursively nested stages. -/
theorem range_after_sourceDehnTwist2 {Y : Type*} (f : Parameters→Y) :
    range (fun a => f (sourceDehnTwist2 a))=range f := by
  change range (f ∘ sourceDehnTwist2)=range f
  rw [range_comp,sourceDehnTwist2.surjective.range_eq,image_univ]

/-- At the top edge of the positively oriented (s,t)-capsule, the boundary
orientation is opposite the original Arc-I core direction ΘI'=4.
These are local determinant checks, not a proof of a global chain degree. -/
theorem top_edge_orientation_check :
    ((0:ℝ)*0-1*(-1)=1) ∧ ((0:ℝ)*0-1*4=(-4:ℝ)) := by norm_num

end Poincare4D.ActualSignedCofaceFramingReview
