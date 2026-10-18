import Poincare4D.FiniteCorridorEmbeddings
import Poincare4D.FiniteKinkLocalAtlas

/-! The entire old generator corridor and each whole local patch map through
one actual common open adjunction, with all port parameters unchanged. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkGeneratorTubes
open Set Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open TwoKinkGeneratorTubes (CorridorOutside corridor oldOutside)
variable {n:ℕ}
abbrev CommonSpace (sign:Fin n→Bool) := AdjunctionSpace (FiniteKinkPlumbing.localPorts sign) commonPort

def modelMap (sign:Fin n→Bool) : CommonSpace sign→FiniteKinkAtlas.ModelSpace sign :=
  OpenAdjunctionCoordinates.map _ _ _ _ id oldOutsideFamily (fun _=>rfl) oldOutsideFamily_port

theorem isOpenEmbedding_modelMap (sign:Fin n→Bool) : IsOpenEmbedding (modelMap sign) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map _ _ _ _ _ _ IsOpenEmbedding.id
    isOpenEmbedding_oldOutsideFamily (fun _=>rfl) oldOutsideFamily_port
    (FiniteKinkPlumbing.injective_localPorts sign) FiniteKinkAtlas.injective_modelLower

def actualMap (sign:Fin n→Bool) : CommonSpace sign→FiniteKinkPlumbing.Space sign :=
  OpenAdjunctionCoordinates.map _ _ _ _ id actualOutsideFamily (fun _=>rfl) actualOutsideFamily_port

theorem isOpenEmbedding_actualMap (sign:Fin n→Bool) : IsOpenEmbedding (actualMap sign) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map _ _ _ _ _ _ IsOpenEmbedding.id
    isOpenEmbedding_actualOutsideFamily (fun _=>rfl) actualOutsideFamily_port
    (FiniteKinkPlumbing.injective_localPorts sign) (FiniteKinkPorts.injective_outsidePort n)

def oldMap (sign:Fin n→Bool) : CommonSpace sign→Σ k,Space (sign k) :=
  FiniteKinkAtlas.modelHomeomorph sign∘modelMap sign

theorem isOpenEmbedding_oldMap (sign:Fin n→Bool) : IsOpenEmbedding (oldMap sign) :=
  (FiniteKinkAtlas.modelHomeomorph sign).isOpenEmbedding.comp (isOpenEmbedding_modelMap sign)

theorem oldMap_local (sign:Fin n→Bool) (k:Fin n) (p:LocalPatch (sign k)) :
    oldMap sign (adjunctionCell _ commonPort ⟨k,p⟩)=⟨k,localInclusion (sign k) p⟩ := rfl

theorem oldMap_outside (sign:Fin n→Bool) (k:Fin n) (p:CorridorOutside) :
    oldMap sign (adjunctionLower (i:=FiniteKinkPlumbing.localPorts sign) commonPort ⟨k,p⟩)=
      ⟨k,outsideInclusion (sign k) (oldOutside p)⟩ := rfl

theorem actualMap_local (sign:Fin n→Bool) (k:Fin n) (p:LocalPatch (sign k)) :
    actualMap sign (adjunctionCell _ commonPort ⟨k,p⟩)=FiniteKinkPlumbing.localInclusion sign k p := rfl

theorem actualMap_outside (sign:Fin n→Bool) (k:Fin n) (p:CorridorOutside) :
    actualMap sign (adjunctionLower (i:=FiniteKinkPlumbing.localPorts sign) commonPort ⟨k,p⟩)=
      FiniteKinkPlumbing.outsideInclusion sign (translatedOutside k p) := rfl

theorem local_mem_oldMap (sign:Fin n→Bool) (k:Fin n) (p:LocalPatch (sign k)) :
    (⟨k,localInclusion (sign k) p⟩:Σ k,Space (sign k))∈range (oldMap sign) :=
  ⟨adjunctionCell _ commonPort ⟨k,p⟩,rfl⟩

theorem outside_mem_oldMap (sign:Fin n→Bool) (k:Fin n) (p:Outside)
    (hp:(p.1:Plane)∈corridor) :
    (⟨k,outsideInclusion (sign k) p⟩:Σ k,Space (sign k))∈range (oldMap sign) :=
  ⟨adjunctionLower (i:=FiniteKinkPlumbing.localPorts sign) commonPort ⟨k,(⟨p.1,hp⟩,p.2)⟩,rfl⟩
end Poincare4D.FiniteKinkGeneratorTubes
