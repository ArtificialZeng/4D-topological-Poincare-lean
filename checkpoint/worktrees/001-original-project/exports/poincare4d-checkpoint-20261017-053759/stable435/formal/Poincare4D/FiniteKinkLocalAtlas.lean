import Poincare4D.FiniteKinkAnnuli
import Poincare4D.SigmaAdjunction
import Poincare4D.AdjunctionReindex
import Poincare4D.CompactPlumbingManifold
import Poincare4D.ActualAttachmentAtlas

/-! Full actual local plumbing pieces, including their two seams, inherit
half-space charts from the original one-kink models by common open annuli. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkAtlas
open Set Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
variable {n:ℕ}
abbrev Model := EuclideanHalfSpace 4

def traceEquiv (n:ℕ) : FiniteKinkPorts.Trace n ≃ Σ _ : Fin n,Ports where
  toFun a:=⟨a.1.1,(a.1.2,a.2)⟩
  invFun a:=⟨(a.1,a.2.1),a.2.2⟩
  left_inv:=by rintro ⟨⟨k,b⟩,p⟩; rfl
  right_inv:=by rintro ⟨k,b,p⟩; rfl

def modelLower (a:FiniteKinkPorts.Trace n) : Σ _ : Fin n,Outside :=
  ⟨a.1.1,outsidePorts (a.1.2,a.2)⟩

abbrev ModelSpace (sign:Fin n→Bool) := AdjunctionSpace (FiniteKinkPlumbing.localPorts sign) modelLower
abbrev CommonSpace (sign:Fin n→Bool) := AdjunctionSpace (FiniteKinkPlumbing.localPorts sign) portCollar

def modelHomeomorph (sign:Fin n→Bool) : ModelSpace sign ≃ₜ Σ k,Space (sign k) :=
  (AdjunctionReindex.homeomorph
    (SigmaAdjunction.cell (fun k=>localPorts (sign k)))
    (SigmaAdjunction.lower (fun _ :Fin n=>outsidePorts)) (traceEquiv n)).trans
    (SigmaAdjunction.homeomorph (fun k=>localPorts (sign k)) (fun _ :Fin n=>outsidePorts))

theorem injective_modelLower : Injective (modelLower (n:=n)) := by
  rintro ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩ h
  have hac:a=c := congrArg Sigma.fst h
  subst c
  have he:(b,x)=(d,y) := injective_outsidePorts (eq_of_heq (Sigma.mk.inj h).2)
  cases he
  rfl

theorem exists_model_chart (sign:Fin n→Bool) (x:ModelSpace sign) :
    ∃e:OpenPartialHomeomorph (ModelSpace sign) Model,x∈e.source := by
  let h:=modelHomeomorph sign
  obtain ⟨k,q,hq⟩ : ∃k q,h x=⟨k,q⟩:=⟨(h x).1,(h x).2,rfl⟩
  obtain ⟨e,he⟩:=CompactPlumbingManifold.exists_chart (sign k) q
  let es:OpenPartialHomeomorph (Σ k,Space (sign k)) Model :=
    e.lift_openEmbedding (f := @Sigma.mk (Fin n) (fun k=>Space (sign k)) k) IsOpenEmbedding.sigmaMk
  refine ⟨h.toOpenPartialHomeomorph.trans es,?_⟩
  change x∈h.toOpenPartialHomeomorph.source ∧ h x∈es.source
  constructor
  · trivial
  · exact ⟨q,he,hq.symm⟩

def modelMap (sign:Fin n→Bool) : CommonSpace sign→ModelSpace sign :=
  OpenAdjunctionCoordinates.map _ _ _ _ id oldCollars (fun _=>rfl) oldCollars_port

def actualMap (sign:Fin n→Bool) : CommonSpace sign→FiniteKinkPlumbing.Space sign :=
  OpenAdjunctionCoordinates.map _ _ _ _ id newCollars (fun _=>rfl) newCollars_port

theorem isOpenEmbedding_modelMap (sign:Fin n→Bool) : IsOpenEmbedding (modelMap sign) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map _ _ _ _ _ _ IsOpenEmbedding.id
    isOpenEmbedding_oldCollars (fun _=>rfl) oldCollars_port
    (FiniteKinkPlumbing.injective_localPorts sign) injective_modelLower

theorem isOpenEmbedding_actualMap (sign:Fin n→Bool) : IsOpenEmbedding (actualMap sign) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map _ _ _ _ _ _ IsOpenEmbedding.id
    isOpenEmbedding_newCollars (fun _=>rfl) newCollars_port
    (FiniteKinkPlumbing.injective_localPorts sign) (FiniteKinkPorts.injective_outsidePort n)

theorem actualMap_cell (sign:Fin n→Bool) (q:FiniteKinkPlumbing.LocalPatches sign) :
    actualMap sign (adjunctionCell _ portCollar q)=FiniteKinkPlumbing.localsInclusion sign q := rfl

theorem exists_chart_local (sign:Fin n→Bool) (q:FiniteKinkPlumbing.LocalPatches sign) :
    ∃e:OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model,
      FiniteKinkPlumbing.localsInclusion sign q∈e.source := by
  let z:CommonSpace sign:=adjunctionCell _ portCollar q
  let : Nonempty (CommonSpace sign):=⟨z⟩
  obtain ⟨e,he⟩:=exists_model_chart sign (modelMap sign z)
  exact ⟨ActualAttachmentAtlas.transportChart _ (isOpenEmbedding_modelMap sign)
    _ (isOpenEmbedding_actualMap sign) e,
    ActualAttachmentAtlas.transportChart_mem _ (isOpenEmbedding_modelMap sign)
      _ (isOpenEmbedding_actualMap sign) e z he⟩
end Poincare4D.FiniteKinkAtlas
