import ActualPuncturedBoundary

/-! A genuine outside piece of a meridian detector for the actual one-kink
punctured boundary. The two port factors are retained; no global glue is
assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.PreferredFramingTraceObligation
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FramingInvariant
open GlobalPlumbingPushOff (NormalDisk)
variable {n : ℕ}

theorem base_sub_center_ne_zero (z : FiniteKinkPorts.Base n)
    (a : FiniteKinkPorts.Label n) : (z : Plane) - FiniteKinkPorts.center a ≠ 0 := by
  intro h
  apply z.property.2
  refine mem_iUnion.mpr ⟨a,?_⟩
  rw [mem_ball,dist_eq_norm,h,norm_zero]
  norm_num [portRadius]

def basePortPhase (a : FiniteKinkPorts.Label n) : C(FiniteKinkPorts.Base n,Circle) where
  toFun z := phase ((z : Plane)-FiniteKinkPorts.center a) (base_sub_center_ne_zero z a)
  continuous_toFun := by
    apply Continuous.subtype_mk
    let f : FiniteKinkPorts.Base n → Plane := fun z => (z : Plane)-FiniteKinkPorts.center a
    have hf : Continuous f := continuous_subtype_val.sub continuous_const
    exact hf.div (Complex.continuous_ofReal.comp hf.norm)
      (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (base_sub_center_ne_zero z a)))

def oneSign (s : Bool) : Fin 1 → Bool := fun _ => s

def signExponent (s : Bool) : ℤ := if s then -1 else 1

def oneBaseFactor (s : Bool) : C(FiniteKinkPorts.Base 1,Circle) where
  toFun z := (basePortPhase ((0 : Fin 1),false) z * basePortPhase ((0 : Fin 1),true) z) ^
    signExponent s
  continuous_toFun :=
    ((basePortPhase ((0 : Fin 1),false)).continuous.mul
      (basePortPhase ((0 : Fin 1),true)).continuous).zpow (signExponent s)

/-- Both port phases are essential: normal phase alone does not match the
signed coordinate interchange on the local plumbing boundary. -/
def outsideDetector (s : Bool) : C(OutsideExterior (oneSign s),Circle) where
  toFun p := outsideNormalPhase (oneSign s) p * oneBaseFactor s p.val.1
  continuous_toFun := (outsideNormalPhase (oneSign s)).continuous.mul
    ((oneBaseFactor s).continuous.comp (continuous_fst.comp continuous_subtype_val))

theorem outsideDetector_formula (s : Bool) (p : OutsideExterior (oneSign s)) :
    outsideDetector s p = phase (p.val.2 : Plane) (outside_normal_ne_zero (oneSign s) p) *
      (phase ((p.val.1 : Plane)-FiniteKinkPorts.center ((0 : Fin 1),false))
          (base_sub_center_ne_zero p.val.1 _) *
        phase ((p.val.1 : Plane)-FiniteKinkPorts.center ((0 : Fin 1),true))
          (base_sub_center_ne_zero p.val.1 _)) ^ signExponent s := rfl

theorem outsideInclusion_boundary (s : Fin n → Bool) (p : OutsideExterior s) :
    FiniteKinkPlumbing.outsideInclusion s p.val ∈ FiniteKinkBoundary.boundarySet s := by
  obtain ⟨y,hy⟩ := p.property
  rw [←hy]
  exact y.val.property

theorem outsideInclusion_not_core (s : Fin n → Bool) (p : OutsideExterior s) :
    (⟨FiniteKinkPlumbing.outsideInclusion s p.val,outsideInclusion_boundary s p⟩ :
      ActualFiniteRawBoundaryFilling.RawBoundary s) ∉ outerCoreSet s := by
  obtain ⟨y,hy⟩ := p.property
  intro h
  apply y.property
  obtain ⟨θ,hθ⟩ := h
  refine ⟨θ,?_⟩
  apply Subtype.ext
  exact (congrArg Subtype.val hθ).trans hy.symm

def outsideToExterior (s : Fin n → Bool) : C(OutsideExterior s,Exterior s) where
  toFun p := ⟨⟨FiniteKinkPlumbing.outsideInclusion s p.val,outsideInclusion_boundary s p⟩,
    outsideInclusion_not_core s p⟩
  continuous_toFun :=
    (((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).continuous.comp
      continuous_subtype_val).subtype_mk _).subtype_mk _

theorem outsideToExterior_original (s : Fin n → Bool) (p : OutsideExterior s) :
    ((outsideToExterior s p).val : FiniteKinkPlumbing.Space s) =
      FiniteKinkPlumbing.outsideInclusion s p.val := rfl

def outerOutsideLift (s : Fin n → Bool) :
    C(loopCircle × PuncturedDisk normalRadius,OutsideExterior s) where
  toFun p := ⟨FiniteKinkPorts.outerMark
      ((FiniteOuterCoordinates.circleCoordinate n).symm p.1,p.2.val),
    ⟨outerPunctured s p,rfl⟩⟩
  continuous_toFun := ((FiniteKinkPorts.continuous_outerMark n).comp
    (((FiniteOuterCoordinates.circleCoordinate n).symm.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem outsideToExterior_outerOutsideLift (s : Fin n → Bool)
    (p : loopCircle × PuncturedDisk normalRadius) :
    outsideToExterior s (outerOutsideLift s p) = outerPunctured s p := rfl

/-- The proposed detector is an ACTUAL-space existence target. It remains open
until a local plumbing formula is matched and the quotient glue is proved. -/
def ActualDetectorExtensionQuestion (s : Bool) : Prop :=
  ∃ D : C(Exterior (oneSign s),Circle),
    ∀ p : OutsideExterior (oneSign s), D (outsideToExterior (oneSign s) p) = outsideDetector s p

end Poincare4D.PreferredFramingTraceObligation
