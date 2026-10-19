import Poincare4D.FiniteKinkRepresentatives
import Poincare4D.PortAnnuli

/-! Common actual open port annuli for arbitrary finite local plumbings.
Both the old block family and the one new outside piece contain them. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkAtlas
open Set Metric Topology Function GlobalSelfPlumbing
open TwoKinkAtlas (Annulus Collar oldCollar isOpenEmbedding_oldCollar)
variable {n:ℕ}
abbrev Collars (n:ℕ):=Σ _ :FiniteKinkPorts.Label n,Collar

theorem outside_lower (a:FiniteKinkPorts.Label n) (z:Plane) (hz:z∈FiniteKinkPorts.outsideBase n):
    portRadius≤dist z (FiniteKinkPorts.center a):=by
  by_contra h
  exact hz.2 (mem_iUnion.mpr ⟨a,mem_ball.mpr (lt_of_not_ge h)⟩)

theorem outside_allow (a:FiniteKinkPorts.Label n) (z:Annulus):
    FiniteKinkPorts.center a+(z:Plane)∈FiniteKinkPorts.outsideBase n:=by
  have hn:=FiniteKinkPorts.norm_center_le a
  have ht:=norm_add_le (FiniteKinkPorts.center a) (z:Plane)
  have hz:=z.2.2
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · norm_num [portRadius,TwoKinkAtlas.width] at hz
    dsimp [FiniteKinkPorts.outerRadius]
    linarith
  · intro h
    obtain ⟨b,hb⟩:=mem_iUnion.mp h
    have hd:=mem_ball.mp hb
    by_cases hab:a=b
    · subst b
      rw [dist_eq_norm,add_sub_cancel_left] at hd
      exact not_lt_of_ge z.2.1 hd
    · have hs:=FiniteKinkPorts.center_separation a b hab
      have htri:=dist_triangle (FiniteKinkPorts.center a)
        (FiniteKinkPorts.center a+(z:Plane)) (FiniteKinkPorts.center b)
      have hx:dist (FiniteKinkPorts.center a) (FiniteKinkPorts.center a+(z:Plane))=‖(z:Plane)‖:=by
        rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
      rw [hx] at htri
      norm_num [portRadius,TwoKinkAtlas.width] at hz hd
      linarith

def newCollar (a:FiniteKinkPorts.Label n):Collar→FiniteKinkPorts.Outside n:=
  TwoKinkAtlas.collarBase (FiniteKinkPorts.outsideBase n) (FiniteKinkPorts.center a) (outside_allow a)

theorem isOpenEmbedding_newCollar (a:FiniteKinkPorts.Label n):IsOpenEmbedding (newCollar a):=
  TwoKinkAtlas.isOpenEmbedding_collarBase _ _ _ (outside_lower a)

def newCollars:Collars n→FiniteKinkPorts.Outside n:=fun p=>newCollar p.1 p.2

theorem injective_newCollars:Injective (newCollars (n:=n)):=by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have he:FiniteKinkPorts.center a+(x.1:Plane)=FiniteKinkPorts.center b+(y.1:Plane):=
    congrArg (fun q:FiniteKinkPorts.Outside n=>(q.1:Plane)) h
  have hab:a=b:=by
    by_contra hab
    have ht:=dist_triangle (FiniteKinkPorts.center a) (FiniteKinkPorts.center a+(x.1:Plane)) (FiniteKinkPorts.center b)
    have hx:dist (FiniteKinkPorts.center a) (FiniteKinkPorts.center a+(x.1:Plane))=‖(x.1:Plane)‖:=by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    have hy:dist (FiniteKinkPorts.center a+(x.1:Plane)) (FiniteKinkPorts.center b)=‖(y.1:Plane)‖:=by
      rw [he,dist_eq_norm,add_sub_cancel_left]
    rw [hx,hy] at ht
    have hs:=FiniteKinkPorts.center_separation a b hab
    have hxn:=x.1.2.2
    have hyn:=y.1.2.2
    norm_num [portRadius,TwoKinkAtlas.width] at hxn hyn
    linarith
  subst b
  exact congrArg (Sigma.mk a) ((isOpenEmbedding_newCollar a).injective h)

theorem isOpenEmbedding_newCollars:IsOpenEmbedding (newCollars (n:=n)):=by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_sigma (fun a=>(isOpenEmbedding_newCollar a).continuous)
  · exact injective_newCollars
  · exact isOpenMap_sigma.mpr (fun a=>(isOpenEmbedding_newCollar a).isOpenMap)

def oldCollars:Collars n→(Σ _ :Fin n,Outside):=fun p=>⟨p.1.1,oldCollar p.1.2 p.2⟩

theorem injective_oldCollars:Injective (oldCollars (n:=n)):=by
  rintro ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩ h
  have hac:a=c:=congrArg Sigma.fst h
  subst c
  have he:(⟨b,x⟩:Σ _ :Bool,Collar)=⟨d,y⟩:=
    TwoKinkAtlas.injective_oldPair (eq_of_heq (Sigma.mk.inj h).2)
  have hbd:b=d:=congrArg Sigma.fst he
  subst d
  have hxy:x=y:=eq_of_heq (Sigma.mk.inj he).2
  subst y
  rfl

theorem isOpenEmbedding_oldCollars:IsOpenEmbedding (oldCollars (n:=n)):=by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · apply continuous_sigma
    rintro ⟨a,b⟩
    exact continuous_sigmaMk.comp (isOpenEmbedding_oldCollar b).continuous
  · exact injective_oldCollars
  · apply isOpenMap_sigma.mpr
    rintro ⟨a,b⟩
    exact isOpenMap_sigmaMk.comp (isOpenEmbedding_oldCollar b).isOpenMap

def portCollar (a:FiniteKinkPorts.Trace n):Collars n:=
  ⟨a.1,(⟨a.2.1,by
    change portRadius≤‖(a.2.1:Plane)‖ ∧ ‖(a.2.1:Plane)‖<portRadius+TwoKinkAtlas.width
    rw [mem_sphere_zero_iff_norm.mp a.2.1.2]
    constructor
    · rfl
    · norm_num [TwoKinkAtlas.width]⟩,a.2.2)⟩

theorem newCollars_port (a:FiniteKinkPorts.Trace n):newCollars (portCollar a)=FiniteKinkPorts.outsidePort a:=rfl

theorem oldCollars_port (a:FiniteKinkPorts.Trace n):oldCollars (portCollar a)=⟨a.1.1,outsidePorts (a.1.2,a.2)⟩:=rfl
end Poincare4D.FiniteKinkAtlas
