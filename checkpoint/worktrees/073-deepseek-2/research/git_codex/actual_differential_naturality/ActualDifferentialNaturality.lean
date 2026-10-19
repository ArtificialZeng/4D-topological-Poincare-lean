import ActualRegularDifferential
import ParameterBaseChange

/-! Lashof pp298–300: the actual differential commutes with continuous
parameter restrictions on a common open neighbourhood of the whole section.
The pullback below changes the parameter only, retaining BOTH spatial points.
This supplies face/time compatibility, not the disk restriction equivalence. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofHandleContract (RegularFamily)

namespace LashofDifferentialNaturality

variable {E P P' P'' M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace P''] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q]

open LashofActualDifferential (FamilyTangent differential)

def parameterPoint (r : C(P',P)) :
    C(FamilyTangent E P' M,FamilyTangent E P M) :=
  ⟨fun z => ⟨((r z.val.1.1,z.val.1.2),z.val.2),z.property⟩,
    (((r.continuous.comp (continuous_fst.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

/-- Actual pullback of any formal representative. No injectivity of the
parameter map is required: injectivity is used only inside a fixed fibre. -/
def reparamFormal (f : C(P × M,Q))
    (F : BundleMapRepresentative
      (pullback (tangentMicrobundle (E := E) (M := M))
        (ContinuousMap.snd : C(P × M,M)))
      (tangentMicrobundle (E := E) (M := Q)) f)
    (r : C(P',P)) : BundleMapRepresentative
      (pullback (tangentMicrobundle (E := E) (M := M))
        (ContinuousMap.snd : C(P' × M,M)))
      (tangentMicrobundle (E := E) (M := Q))
      (f.comp ⟨fun z => (r z.1,z.2),
        (r.continuous.comp continuous_fst).prodMk continuous_snd⟩) where
  source := parameterPoint (E := E) r ⁻¹' F.source
  open_source := F.open_source.preimage (parameterPoint (E := E) r).continuous
  section_mem_source b := F.section_mem_source (r b.1,b.2)
  toFun := F.toFun ∘ parameterPoint (E := E) r
  continuousOn_toFun := F.continuousOn_toFun.comp
    (parameterPoint (E := E) r).continuous.continuousOn (fun _ hz => hz)
  map_section b := F.map_section (r b.1,b.2)
  projection_eq z hz := F.projection_eq (parameterPoint (E := E) r z) hz
  fibre_injective b := by
    intro z hz w hw heq
    have hzbase : z.val.1 = b := hz.2
    have hwbase : w.val.1 = b := hw.2
    have he := F.fibre_injective (r b.1,b.2)
      ⟨hz.1,by change (r z.val.1.1,z.val.1.2) = (r b.1,b.2); rw [hzbase]⟩
      ⟨hw.1,by change (r w.val.1.1,w.val.1.2) = (r b.1,b.2); rw [hwbase]⟩ heq
    exact Subtype.ext (Prod.ext (hzbase.trans hwbase.symm)
      (congrArg (fun q : FamilyTangent E P M => q.val.2) he))

/-- The naturality formula is literal on every physical tangent point. The
common-source theorem below also certifies where both representatives live. -/
theorem differential_reparam_apply
    [T2Space (P × M)] [ParacompactSpace (P × M)]
    [T2Space (P' × M)] [ParacompactSpace (P' × M)]
    (g : RegularFamily P M Q) (r : C(P',P)) (z : FamilyTangent E P' M) :
    (differential (E := E) (g.reparam r)).toFun z =
      (reparamFormal g.eval (differential (E := E) g) r).toFun z := rfl

/-- One actual neighbourhood of the ENTIRE section, simultaneously for all
new parameters. Covers face inclusions, repeated parameters and time slices. -/
theorem exists_common_parameter_differential_source
    [T2Space (P × M)] [ParacompactSpace (P × M)]
    [T2Space (P' × M)] [ParacompactSpace (P' × M)]
    (g : RegularFamily P M Q) (r : C(P',P)) :
    ∃ S : Set (FamilyTangent E P' M), IsOpen S ∧
      (∀ b : P' × M,
        (pullback (tangentMicrobundle (E := E) (M := M))
          (ContinuousMap.snd : C(P' × M,M))).sectionMap b ∈ S) ∧
      S ⊆ (differential (E := E) (g.reparam r)).source ∧
      S ⊆ (reparamFormal g.eval (differential (E := E) g) r).source ∧
      ∀ z ∈ S, (differential (E := E) (g.reparam r)).toFun z =
        (reparamFormal g.eval (differential (E := E) g) r).toFun z := by
  let D := differential (E := E) (g.reparam r)
  let R := reparamFormal g.eval (differential (E := E) g) r
  exact ⟨D.source ∩ R.source,D.open_source.inter R.open_source,
    fun b => ⟨D.section_mem_source b,R.section_mem_source b⟩,
    inter_subset_left,inter_subset_right,
    fun z _ => differential_reparam_apply g r z⟩

end LashofDifferentialNaturality
