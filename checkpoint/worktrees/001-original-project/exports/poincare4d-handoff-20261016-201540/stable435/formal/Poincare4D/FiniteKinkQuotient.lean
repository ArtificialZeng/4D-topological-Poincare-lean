import Poincare4D.FiniteKinkPorts
import Poincare4D.AdjunctionOffTrace

/-! One genuine outside disk bundle with 2*n distinct holes, filled by n
signed local plumbing pieces. All topological separation is derived from
the actual finite ordinary adjunction. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkPlumbing
open Set Metric Topology Function DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane Torus LocalPatch)
variable {n:ℕ}

abbrev LocalPatches (sign:Fin n→Bool):=Σk,LocalPatch (sign k)

def localPorts (sign:Fin n→Bool) (a:FiniteKinkPorts.Trace n):LocalPatches sign:=
  ⟨a.1.1,GlobalSelfPlumbing.localPorts (sign a.1.1) (a.1.2,a.2)⟩

theorem continuous_localPorts (sign:Fin n→Bool):Continuous (localPorts sign):=by
  apply continuous_sigma
  intro a
  have hs:Continuous (@Sigma.mk (Fin n) (fun k=>LocalPatch (sign k)) a.1):=continuous_sigmaMk
  have hp:Continuous (fun p:Torus=>GlobalSelfPlumbing.localPorts (sign a.1) (a.2,p)):=
    (GlobalSelfPlumbing.continuous_localPorts (sign a.1)).comp (continuous_const.prodMk continuous_id)
  exact hs.comp hp

theorem injective_localPorts (sign:Fin n→Bool):Injective (localPorts sign):=by
  rintro ⟨⟨k,b⟩,x⟩ ⟨⟨j,c⟩,y⟩ h
  have hkj:k=j:=congrArg Sigma.fst h
  subst j
  have he:(b,x)=(c,y):=(GlobalSelfPlumbing.injective_localPorts (sign k))
    (eq_of_heq (Sigma.mk.inj h).2)
  have hbc:b=c:=congrArg Prod.fst he
  have hxy:x=y:=congrArg Prod.snd he
  subst c
  subst y
  rfl

theorem isClosedEmbedding_localPorts (sign:Fin n→Bool):IsClosedEmbedding (localPorts sign):=
  (continuous_localPorts sign).isClosedEmbedding (injective_localPorts sign)

abbrev Space (sign:Fin n→Bool):=AdjunctionSpace (localPorts sign) (FiniteKinkPorts.outsidePort (n:=n))

instance instCompactSpace (sign:Fin n→Bool):CompactSpace (Space sign):=
  (isQuotientMap_adjunctionMk (localPorts sign) FiniteKinkPorts.outsidePort).surjective.compactSpace
    (continuous_adjunctionMk _ _)

instance instT2Space (sign:Fin n→Bool):T2Space (Space sign):=
  Manifold.Attachment.adjunction_t2Space (localPorts sign) FiniteKinkPorts.outsidePort
    (injective_localPorts sign) (FiniteKinkPorts.injective_outsidePort n)
    (continuous_localPorts sign) (FiniteKinkPorts.continuous_outsidePort n)

def localsInclusion (sign:Fin n→Bool):LocalPatches sign→Space sign:=
  adjunctionCell (localPorts sign) FiniteKinkPorts.outsidePort

def outsideInclusion (sign:Fin n→Bool):FiniteKinkPorts.Outside n→Space sign:=
  adjunctionLower (i:=localPorts sign) FiniteKinkPorts.outsidePort

def localInclusion (sign:Fin n→Bool) (k:Fin n):LocalPatch (sign k)→Space sign:=
  fun x=>localsInclusion sign ⟨k,x⟩

theorem isClosedEmbedding_localsInclusion (sign:Fin n→Bool):IsClosedEmbedding (localsInclusion sign):=
  Manifold.Attachment.isClosedEmbedding_adjunctionCell (localPorts sign) FiniteKinkPorts.outsidePort
    (injective_localPorts sign) (FiniteKinkPorts.injective_outsidePort n)
    (continuous_localPorts sign) (FiniteKinkPorts.continuous_outsidePort n)

theorem isClosedEmbedding_outsideInclusion (sign:Fin n→Bool):IsClosedEmbedding (outsideInclusion sign):=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower (localPorts sign) FiniteKinkPorts.outsidePort
    (injective_localPorts sign) (FiniteKinkPorts.injective_outsidePort n)
    (continuous_localPorts sign) (FiniteKinkPorts.continuous_outsidePort n)

theorem isClosedEmbedding_localInclusion (sign:Fin n→Bool) (k:Fin n):
    IsClosedEmbedding (localInclusion sign k):=
  (isClosedEmbedding_localsInclusion sign).comp IsClosedEmbedding.sigmaMk

theorem port_coherence (sign:Fin n→Bool) (a:FiniteKinkPorts.Trace n):
    localInclusion sign a.1.1 (GlobalSelfPlumbing.localPorts (sign a.1.1) (a.1.2,a.2))=
      outsideInclusion sign (FiniteKinkPorts.outsidePort a):=
  adjunction_coherence (localPorts sign) FiniteKinkPorts.outsidePort a

theorem inclusions_cover (sign:Fin n→Bool):
    range (localsInclusion sign)∪range (outsideInclusion sign)=univ:=
  Manifold.Attachment.adjunction_inclusions_cover _ _

theorem disjoint_locals (sign:Fin n→Bool):
    Pairwise (fun k j=>Disjoint (range (localInclusion sign k)) (range (localInclusion sign j))):=by
  intro k j hkj
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  exact hkj (congrArg Sigma.fst ((isClosedEmbedding_localsInclusion sign).injective h)).symm

def outerMark (sign:Fin n→Bool):FiniteKinkPorts.OuterTorus n→Space sign:=
  outsideInclusion sign ∘ FiniteKinkPorts.outerMark

theorem isClosedEmbedding_outerMark (sign:Fin n→Bool):IsClosedEmbedding (outerMark sign):=
  (isClosedEmbedding_outsideInclusion sign).comp (FiniteKinkPorts.isClosedEmbedding_outerMark n)

theorem disjoint_outerMark_locals (sign:Fin n→Bool):
    Disjoint (range (outerMark sign)) (range (localsInclusion sign)):=by
  rw [disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨x,hx⟩
  obtain ⟨q,_,he⟩:=(adjunction_cell_eq_lower_iff (localPorts sign) FiniteKinkPorts.outsidePort
    (FiniteKinkPorts.injective_outsidePort n) x (FiniteKinkPorts.outerMark a)).mp hx
  exact disjoint_left.mp (FiniteKinkPorts.disjoint_outerMark_ports n) ⟨a,rfl⟩ ⟨q,he⟩

def outerOpen (n:ℕ):Set (FiniteKinkPorts.Outside n):={q | FiniteKinkPorts.bandRadius n<‖(q.1:Plane)‖}

theorem isOpen_outerOpen (n:ℕ):IsOpen (outerOpen n):=
  isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_fst).norm)

theorem outerOpen_misses_ports (n:ℕ):Disjoint (outerOpen n) (range (FiniteKinkPorts.outsidePort (n:=n))):=by
  rw [disjoint_left]
  rintro _ h ⟨a,rfl⟩
  change FiniteKinkPorts.bandRadius n<‖FiniteKinkPorts.center a.1+(a.2.1:Plane)‖ at h
  have hn:=FiniteKinkPorts.port_base_norm_le a.1 a.2.1
  dsimp [FiniteKinkPorts.bandRadius,FiniteKinkPorts.outerRadius] at h
  linarith

def outerOpenMap (sign:Fin n→Bool):outerOpen n→Space sign:=outsideInclusion sign ∘ Subtype.val

theorem isOpenEmbedding_outerOpenMap (sign:Fin n→Bool):IsOpenEmbedding (outerOpenMap sign):=by
  let j:outerOpen n→AdjunctionOffTrace.ParentAway (FiniteKinkPorts.outsidePort (n:=n)):=
    fun x=>⟨x,fun h=>disjoint_left.mp (outerOpen_misses_ports n) x.2 h⟩
  have hj:IsOpenEmbedding j:=by
    apply IsOpenEmbedding.of_comp _
      (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    exact (isOpen_outerOpen n).isOpenEmbedding_subtypeVal
  exact (AdjunctionOffTrace.isOpenEmbedding_parentAwayMap (localPorts sign) FiniteKinkPorts.outsidePort
    (injective_localPorts sign) (FiniteKinkPorts.isClosedEmbedding_outsidePort n).isClosed_range).comp hj

theorem range_outerMark_subset_outerOpenMap (sign:Fin n→Bool):
    range (outerMark sign)⊆range (outerOpenMap sign):=by
  rintro _ ⟨a,rfl⟩
  refine ⟨⟨FiniteKinkPorts.outerMark a,?_⟩,rfl⟩
  change FiniteKinkPorts.bandRadius n<‖(a.1:Plane)‖
  rw [mem_sphere_zero_iff_norm.mp a.1.2]
  dsimp [FiniteKinkPorts.bandRadius]
  linarith
end Poincare4D.FiniteKinkPlumbing
