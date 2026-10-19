import Poincare4D.CorridorEmbeddings
import Poincare4D.LocalPlumbingPortSwap
import Poincare4D.SigmaAdjunction
import Poincare4D.AdjunctionReindex

/-! A genuine common open adjunction contains each entire old generator and
maps into the actual two-kink quotient. The trace permutation is explicit. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkGeneratorTubes
open Set Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing

def traceFlip : TwoKinkPorts.Trace≃TwoKinkPorts.Trace where
  toFun a:=⟨(a.1.1,!a.1.2),a.2⟩
  invFun a:=⟨(a.1.1,!a.1.2),a.2⟩
  left_inv:=by rintro ⟨⟨k,b⟩,p⟩;cases b <;> rfl
  right_inv:=by rintro ⟨⟨k,b⟩,p⟩;cases b <;> rfl

def traceEquiv : TwoKinkPorts.Trace≃Σ _ : Bool,Ports where
  toFun a:=⟨a.1.1,(a.1.2,a.2)⟩
  invFun a:=⟨(a.1,a.2.1),a.2.2⟩
  left_inv:=by rintro ⟨⟨k,b⟩,p⟩;rfl
  right_inv:=by rintro ⟨k,b,p⟩;rfl

def modelLower (a : TwoKinkPorts.Trace) : Σ _ : Bool,Outside :=
  ⟨a.1.1,outsidePorts (a.1.2,a.2)⟩

abbrev ModelSpace (sign : Bool→Bool) := AdjunctionSpace (TwoKinkPlumbing.localPorts sign) modelLower
abbrev CommonSpace (sign : Bool→Bool) := AdjunctionSpace (TwoKinkPlumbing.localPorts sign) commonPort
abbrev FlippedSpace (sign : Bool→Bool) :=
  AdjunctionSpace (TwoKinkPlumbing.localPorts sign∘traceFlip) (TwoKinkPorts.outsidePort∘traceFlip)

def modelHomeomorph (sign : Bool→Bool) : ModelSpace sign≃ₜΣ k,Space (sign k) :=
  (AdjunctionReindex.homeomorph
    (SigmaAdjunction.cell (fun k=>localPorts (sign k)))
    (SigmaAdjunction.lower (fun _ : Bool=>outsidePorts)) traceEquiv).trans
      (SigmaAdjunction.homeomorph (fun k=>localPorts (sign k)) (fun _ : Bool=>outsidePorts))

theorem injective_modelLower : Injective modelLower := by
  rintro ⟨⟨k,b⟩,p⟩ ⟨⟨j,c⟩,q⟩ h
  have hkj:k=j := congrArg Sigma.fst h
  subst j
  have he:(b,p)=(c,q) := injective_outsidePorts (eq_of_heq (Sigma.mk.inj h).2)
  cases he
  rfl

def localsSwap (sign : Bool→Bool) : TwoKinkPlumbing.LocalPatches sign→TwoKinkPlumbing.LocalPatches sign :=
  Sigma.map id (fun k=>LocalPlumbingPortSwap.localPortSwap (sign k))

theorem isOpenEmbedding_localsSwap (sign : Bool→Bool) : IsOpenEmbedding (localsSwap sign) :=
  (Topology.isOpenEmbedding_sigmaMap Function.injective_id).mpr
    (fun k=>(LocalPlumbingPortSwap.localPortSwap (sign k)).isOpenEmbedding)

theorem localsSwap_port (sign : Bool→Bool) (a : TwoKinkPorts.Trace) :
    localsSwap sign (TwoKinkPlumbing.localPorts sign a)=TwoKinkPlumbing.localPorts sign (traceFlip a) := by
  apply congrArg (Sigma.mk a.1.1)
  exact LocalPlumbingPortSwap.localPortSwap_ports (sign a.1.1) a.1.2 a.2

def modelMap (sign : Bool→Bool) : CommonSpace sign→ModelSpace sign :=
  OpenAdjunctionCoordinates.map _ _ _ _ id oldOutsideFamily (fun _=>rfl) oldOutsideFamily_port

theorem isOpenEmbedding_modelMap (sign : Bool→Bool) : IsOpenEmbedding (modelMap sign) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map _ _ _ _ _ _ IsOpenEmbedding.id
    isOpenEmbedding_oldOutsideFamily (fun _=>rfl) oldOutsideFamily_port
    (TwoKinkPlumbing.injective_localPorts sign) injective_modelLower

def flippedMap (sign : Bool→Bool) : CommonSpace sign→FlippedSpace sign :=
  OpenAdjunctionCoordinates.map _ _ _ _ (localsSwap sign) actualOutsideFamily
    (localsSwap_port sign) actualOutsideFamily_port

theorem isOpenEmbedding_flippedMap (sign : Bool→Bool) : IsOpenEmbedding (flippedMap sign) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map _ _ _ _ _ _ (isOpenEmbedding_localsSwap sign)
    isOpenEmbedding_actualOutsideFamily (localsSwap_port sign) actualOutsideFamily_port
    ((TwoKinkPlumbing.injective_localPorts sign).comp traceFlip.injective)
    (TwoKinkPorts.injective_outsidePort.comp traceFlip.injective)

def actualHomeomorph (sign : Bool→Bool) : FlippedSpace sign≃ₜTwoKinkPlumbing.Space sign :=
  AdjunctionReindex.homeomorph (TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort traceFlip

def actualMap (sign : Bool→Bool) : CommonSpace sign→TwoKinkPlumbing.Space sign :=
  actualHomeomorph sign∘flippedMap sign

theorem isOpenEmbedding_actualMap (sign : Bool→Bool) : IsOpenEmbedding (actualMap sign) :=
  (actualHomeomorph sign).isOpenEmbedding.comp (isOpenEmbedding_flippedMap sign)

def oldMap (sign : Bool→Bool) : CommonSpace sign→Σ k,Space (sign k) :=
  modelHomeomorph sign∘modelMap sign

theorem isOpenEmbedding_oldMap (sign : Bool→Bool) : IsOpenEmbedding (oldMap sign) :=
  (modelHomeomorph sign).isOpenEmbedding.comp (isOpenEmbedding_modelMap sign)

theorem oldMap_local (sign : Bool→Bool) (k : Bool) (p : LocalPatch (sign k)) :
    oldMap sign (adjunctionCell _ commonPort ⟨k,p⟩)=⟨k,localInclusion (sign k) p⟩ := rfl

theorem oldMap_outside (sign : Bool→Bool) (k : Bool) (p : CorridorOutside) :
    oldMap sign (adjunctionLower (i:=TwoKinkPlumbing.localPorts sign) commonPort ⟨k,p⟩)=
      ⟨k,outsideInclusion (sign k) (oldOutside p)⟩ := rfl

theorem actualMap_local (sign : Bool→Bool) (k : Bool) (p : LocalPatch (sign k)) :
    actualMap sign (adjunctionCell _ commonPort ⟨k,p⟩)=
      TwoKinkPlumbing.localInclusion sign k (LocalPlumbingPortSwap.localPortSwap (sign k) p) := rfl

theorem actualMap_outside (sign : Bool→Bool) (k : Bool) (p : CorridorOutside) :
    actualMap sign (adjunctionLower (i:=TwoKinkPlumbing.localPorts sign) commonPort ⟨k,p⟩)=
      TwoKinkPlumbing.outsideInclusion sign (compressedOutside k p) := rfl

/-- Every whole local patch is present, not just a small port collar. -/
theorem local_mem_oldMap (sign : Bool→Bool) (k : Bool) (p : LocalPatch (sign k)) :
    (⟨k,localInclusion (sign k) p⟩:Σ k,Space (sign k))∈range (oldMap sign) :=
  ⟨adjunctionCell _ commonPort ⟨k,p⟩,rfl⟩

theorem outside_mem_oldMap (sign : Bool→Bool) (k : Bool) (p : Outside)
    (hp : (p.1:Plane)∈corridor) :
    (⟨k,outsideInclusion (sign k) p⟩:Σ k,Space (sign k))∈range (oldMap sign) :=
  ⟨adjunctionLower (i:=TwoKinkPlumbing.localPorts sign) commonPort ⟨k,(⟨p.1,hp⟩,p.2)⟩,rfl⟩

end Poincare4D.TwoKinkGeneratorTubes
