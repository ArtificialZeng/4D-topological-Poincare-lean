import FiniteConcaveCollarTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteConcaveCollarPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates

abbrev ParameterDomain := LocalPlumbingInwardCollar.Time ×
  Ioo (-normalRadius) normalRadius × AngleWindow × AngleWindow

def unpack (p : domain) : ParameterDomain :=
  (⟨p.val.1.val.2,p.val.1.property,p.property.1⟩,
   ⟨p.val.1.val.1,p.property.2.1⟩,
   ⟨p.val.2.1,p.property.2.2.1⟩,⟨p.val.2.2,p.property.2.2.2⟩)

def pack (p : ParameterDomain) : domain :=
  ⟨(⟨(p.2.1.val,p.1.val),p.1.property.1⟩,(p.2.2.1.val,p.2.2.2.val)),
    p.1.property.2,p.2.1.property,p.2.2.1.property,p.2.2.2.property⟩

def parameterHomeomorph : domain ≃ₜ ParameterDomain where
  toFun := unpack
  invFun := pack
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl
  continuous_toFun := by unfold unpack; fun_prop
  continuous_invFun := by unfold pack; fun_prop

def intervalInclusion : Ioo (-normalRadius) normalRadius → Icc (-normalRadius) normalRadius :=
  Set.inclusion (fun _ h => ⟨h.1.le,h.2.le⟩)

theorem isOpenEmbedding_intervalInclusion : IsOpenEmbedding intervalInclusion := by
  unfold intervalInclusion
  apply IsOpenEmbedding.inclusion
  exact isOpen_Ioo.preimage continuous_subtype_val

theorem isOpenEmbedding_parameters (c d : ℝ) : IsOpenEmbedding (parameters c d) := by
  exact ((IsOpenEmbedding.id).prodMap (isOpenEmbedding_intervalInclusion.prodMap
    ((isOpenEmbedding_phaseWindow c).prodMap (isOpenEmbedding_phaseWindow d)))).comp
    parameterHomeomorph.isOpenEmbedding

theorem isOpen_domain : IsOpen domain :=
  (isOpen_lt (continuous_subtype_val.comp continuous_fst).snd continuous_const).inter
    ((isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst).fst).inter
      ((isOpen_Ioo.preimage continuous_snd.fst).inter (isOpen_Ioo.preimage continuous_snd.snd)))

def center : domain :=
  ⟨(⟨(0,0),le_refl 0⟩,(0,0)),by
    constructor
    · norm_num
    constructor
    · norm_num [normalRadius]
    constructor <;> constructor <;> linarith [Real.pi_pos]⟩

theorem center_raw : raw center.val = ((0,0),(0,0)) := rfl

end Poincare4D.ActualFiniteConcaveCollarPS
