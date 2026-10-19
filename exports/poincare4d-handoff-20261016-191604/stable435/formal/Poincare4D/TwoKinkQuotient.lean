import Poincare4D.TwoKinkPorts
import Poincare4D.AdjunctionOffTrace

/-! Two signed local plumbing patches glued into the four distinct holes of
one actual outside disk bundle. Compactness and separation are proved for
this literal quotient. Its disk core and manifold atlas are separate tasks. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkPlumbing
open Set Metric Topology Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane Torus OuterTorus LocalPatch)

abbrev LocalPatches (sign : Bool→Bool) := Σk,LocalPatch (sign k)

def localPorts (sign : Bool→Bool) (a : TwoKinkPorts.Trace) : LocalPatches sign :=
  ⟨a.1.1,GlobalSelfPlumbing.localPorts (sign a.1.1) (a.1.2,a.2)⟩

theorem continuous_localPorts (sign : Bool→Bool) : Continuous (localPorts sign) := by
  apply continuous_sigma
  intro a
  have hs : Continuous (@Sigma.mk Bool (fun k=>LocalPatch (sign k)) a.1) := continuous_sigmaMk
  have hp : Continuous (fun x : Torus=>GlobalSelfPlumbing.localPorts (sign a.1) (a.2,x)) :=
    (GlobalSelfPlumbing.continuous_localPorts (sign a.1)).comp (continuous_const.prodMk continuous_id)
  exact hs.comp hp

theorem injective_localPorts (sign : Bool→Bool) : Injective (localPorts sign) := by
  rintro ⟨⟨k,b⟩,x⟩ ⟨⟨j,c⟩,y⟩ h
  have hkj : k=j := congrArg Sigma.fst h
  subst j
  have he : (b,x)=(c,y) := (GlobalSelfPlumbing.injective_localPorts (sign k))
    (eq_of_heq (Sigma.mk.inj h).2)
  have hbc : b=c := congrArg Prod.fst he
  have hxy : x=y := congrArg Prod.snd he
  subst c
  subst y
  rfl

theorem isClosedEmbedding_localPorts (sign : Bool→Bool) : IsClosedEmbedding (localPorts sign) :=
  (continuous_localPorts sign).isClosedEmbedding (injective_localPorts sign)

abbrev Space (sign : Bool→Bool) := AdjunctionSpace (localPorts sign) TwoKinkPorts.outsidePort

instance instCompactSpace (sign : Bool→Bool) : CompactSpace (Space sign) :=
  (isQuotientMap_adjunctionMk (localPorts sign) TwoKinkPorts.outsidePort).surjective.compactSpace
    (continuous_adjunctionMk _ _)

instance instT2Space (sign : Bool→Bool) : T2Space (Space sign) :=
  Manifold.Attachment.adjunction_t2Space (localPorts sign) TwoKinkPorts.outsidePort
    (injective_localPorts sign) TwoKinkPorts.injective_outsidePort
    (continuous_localPorts sign) TwoKinkPorts.continuous_outsidePort

def localsInclusion (sign : Bool→Bool) : LocalPatches sign→Space sign :=
  adjunctionCell (localPorts sign) TwoKinkPorts.outsidePort

def outsideInclusion (sign : Bool→Bool) : TwoKinkPorts.Outside→Space sign :=
  adjunctionLower (i:=localPorts sign) TwoKinkPorts.outsidePort

def localInclusion (sign : Bool→Bool) (k : Bool) : LocalPatch (sign k)→Space sign :=
  fun x=>localsInclusion sign ⟨k,x⟩

theorem isClosedEmbedding_localsInclusion (sign : Bool→Bool) : IsClosedEmbedding (localsInclusion sign) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionCell (localPorts sign) TwoKinkPorts.outsidePort
    (injective_localPorts sign) TwoKinkPorts.injective_outsidePort
    (continuous_localPorts sign) TwoKinkPorts.continuous_outsidePort

theorem isClosedEmbedding_outsideInclusion (sign : Bool→Bool) : IsClosedEmbedding (outsideInclusion sign) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower (localPorts sign) TwoKinkPorts.outsidePort
    (injective_localPorts sign) TwoKinkPorts.injective_outsidePort
    (continuous_localPorts sign) TwoKinkPorts.continuous_outsidePort

theorem isClosedEmbedding_localInclusion (sign : Bool→Bool) (k : Bool) :
    IsClosedEmbedding (localInclusion sign k) :=
  (isClosedEmbedding_localsInclusion sign).comp IsClosedEmbedding.sigmaMk

theorem port_coherence (sign : Bool→Bool) (a : TwoKinkPorts.Trace) :
    localInclusion sign a.1.1 (GlobalSelfPlumbing.localPorts (sign a.1.1) (a.1.2,a.2))=
      outsideInclusion sign (TwoKinkPorts.outsidePort a) :=
  adjunction_coherence (localPorts sign) TwoKinkPorts.outsidePort a

def outerMark (sign : Bool→Bool) : OuterTorus→Space sign :=
  outsideInclusion sign ∘ TwoKinkPorts.outerMark

theorem isClosedEmbedding_outerMark (sign : Bool→Bool) : IsClosedEmbedding (outerMark sign) :=
  (isClosedEmbedding_outsideInclusion sign).comp TwoKinkPorts.isClosedEmbedding_outerMark

theorem disjoint_outerMark_locals (sign : Bool→Bool) :
    Disjoint (range (outerMark sign)) (range (localsInclusion sign)) := by
  rw [disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨x,hx⟩
  obtain ⟨q,_,he⟩ := (adjunction_cell_eq_lower_iff (localPorts sign) TwoKinkPorts.outsidePort
    TwoKinkPorts.injective_outsidePort x (TwoKinkPorts.outerMark a)).mp hx
  exact disjoint_left.mp TwoKinkPorts.disjoint_outerMark_ports ⟨a,rfl⟩ ⟨q,he⟩

def outerOpen : Set TwoKinkPorts.Outside := {q | 2<‖(q.1:Plane)‖}

theorem isOpen_outerOpen : IsOpen outerOpen :=
  isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_fst).norm)

theorem outerOpen_misses_ports : Disjoint outerOpen (range TwoKinkPorts.outsidePort) := by
  rw [disjoint_left]
  rintro _ h ⟨q,rfl⟩
  change 2<‖TwoKinkPorts.center q.1+(q.2.1:Plane)‖ at h
  have hn := TwoKinkPorts.port_base_norm_le q.1 q.2.1
  linarith

def outerOpenMap (sign : Bool→Bool) : outerOpen→Space sign := outsideInclusion sign ∘ Subtype.val

/-- An entire actual open neighborhood of the retained outer marking
survives both plumbing identifications. -/
theorem isOpenEmbedding_outerOpenMap (sign : Bool→Bool) : IsOpenEmbedding (outerOpenMap sign) := by
  let j : outerOpen→AdjunctionOffTrace.ParentAway TwoKinkPorts.outsidePort :=
    fun x=>⟨x,fun h=>disjoint_left.mp outerOpen_misses_ports x.2 h⟩
  have hj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_comp _
      TwoKinkPorts.isClosedEmbedding_outsidePort.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    exact isOpen_outerOpen.isOpenEmbedding_subtypeVal
  exact (AdjunctionOffTrace.isOpenEmbedding_parentAwayMap (localPorts sign) TwoKinkPorts.outsidePort
    (injective_localPorts sign) TwoKinkPorts.isClosedEmbedding_outsidePort.isClosed_range).comp hj

theorem range_outerMark_subset_outerOpenMap (sign : Bool→Bool) :
    range (outerMark sign)⊆range (outerOpenMap sign) := by
  rintro _ ⟨a,rfl⟩
  refine ⟨⟨TwoKinkPorts.outerMark a,?_⟩,rfl⟩
  change 2<‖(a.1:Plane)‖
  rw [mem_sphere_zero_iff_norm.mp a.1.2]
  norm_num
end Poincare4D.TwoKinkPlumbing
