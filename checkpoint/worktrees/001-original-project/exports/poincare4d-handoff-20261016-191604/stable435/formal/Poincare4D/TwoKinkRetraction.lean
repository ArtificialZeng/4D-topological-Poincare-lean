import Poincare4D.TwoKinkCoreRange
import Poincare4D.GlobalPlumbingRetraction

/-! The original local axes homotopies and the outside normal contraction
descend jointly through all four actual ports of the two-kink quotient. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkRetraction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane Torus OuterTorus)

def traceContraction (t : I) (a : TwoKinkPorts.Trace) : TwoKinkPorts.Trace :=
  ⟨a.1,GlobalPlumbingRetraction.portContraction t a.2⟩

def outsideHomotopy (p : I×TwoKinkPorts.Outside) : TwoKinkPorts.Outside :=
  (p.2.1,GlobalPlumbingRetraction.normalContraction p.1 p.2.2)

theorem continuous_outsideHomotopy : Continuous outsideHomotopy :=
  (continuous_fst.comp continuous_snd).prodMk
    (GlobalPlumbingRetraction.continuous_normalContraction.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem outsideHomotopy_port (t : I) (a : TwoKinkPorts.Trace) :
    outsideHomotopy (t,TwoKinkPorts.outsidePort a)=TwoKinkPorts.outsidePort (traceContraction t a) := rfl

def localsHomotopy (sign : Bool→Bool) (p : I×TwoKinkPlumbing.LocalPatches sign) :
    TwoKinkPlumbing.LocalPatches sign :=
  ⟨p.2.1,GlobalPlumbingRetraction.localHomotopy (sign p.2.1) (p.1,p.2.2)⟩

theorem continuous_localsHomotopy (sign : Bool→Bool) : Continuous (localsHomotopy sign) := by
  let e : I×TwoKinkPlumbing.LocalPatches sign ≃ₜ
      Σk,GlobalSelfPlumbing.LocalPatch (sign k)×I :=
    (Homeomorph.prodComm _ _).trans (Homeomorph.sigmaProdDistrib (X:=fun k=>GlobalSelfPlumbing.LocalPatch (sign k)) (Y:=I))
  have hg : Continuous (fun p : Σk,GlobalSelfPlumbing.LocalPatch (sign k)×I=>
      (⟨p.1,GlobalPlumbingRetraction.localHomotopy (sign p.1) (p.2.2,p.2.1)⟩ : TwoKinkPlumbing.LocalPatches sign)) := by
    apply continuous_sigma
    intro k
    exact continuous_sigmaMk.comp
      ((GlobalPlumbingRetraction.continuous_localHomotopy (sign k)).comp continuous_swap)
  exact hg.comp e.continuous

theorem localsHomotopy_port (sign : Bool→Bool) (t : I) (a : TwoKinkPorts.Trace) :
    localsHomotopy sign (t,TwoKinkPlumbing.localPorts sign a)=
      TwoKinkPlumbing.localPorts sign (traceContraction t a) := by
  apply congrArg (Sigma.mk a.1.1)
  exact GlobalPlumbingRetraction.localHomotopy_port (sign a.1.1) t (a.1.2,a.2)

private def homotopyRep (sign : Bool→Bool) (t : I) :
    TwoKinkPlumbing.LocalPatches sign ⊕ TwoKinkPorts.Outside→TwoKinkPlumbing.Space sign :=
  Sum.elim (fun x=>TwoKinkPlumbing.localsInclusion sign (localsHomotopy sign (t,x)))
    (fun x=>TwoKinkPlumbing.outsideInclusion sign (outsideHomotopy (t,x)))

private theorem homotopyRep_rel (sign : Bool→Bool) (t : I)
    (x y : TwoKinkPlumbing.LocalPatches sign ⊕ TwoKinkPorts.Outside)
    (h : adjunctionRel (TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort x y) :
    homotopyRep sign t x=homotopyRep sign t y := by
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · change TwoKinkPlumbing.localsInclusion sign (localsHomotopy sign (t,TwoKinkPlumbing.localPorts sign a))=
      TwoKinkPlumbing.outsideInclusion sign (outsideHomotopy (t,TwoKinkPorts.outsidePort a))
    rw [localsHomotopy_port,outsideHomotopy_port]
    exact TwoKinkPlumbing.port_coherence sign (traceContraction t a)
  · change TwoKinkPlumbing.outsideInclusion sign (outsideHomotopy (t,TwoKinkPorts.outsidePort a))=
      TwoKinkPlumbing.localsInclusion sign (localsHomotopy sign (t,TwoKinkPlumbing.localPorts sign a))
    rw [localsHomotopy_port,outsideHomotopy_port]
    exact (TwoKinkPlumbing.port_coherence sign (traceContraction t a)).symm

def homotopyFun (sign : Bool→Bool) (p : I×TwoKinkPlumbing.Space sign) : TwoKinkPlumbing.Space sign :=
  Quot.lift (homotopyRep sign p.1) (homotopyRep_rel sign p.1) p.2

theorem continuous_homotopyFun (sign : Bool→Bool) : Continuous (homotopyFun sign) := by
  apply (isQuotientMap_adjunctionMk (TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort).continuous_lift_prod_right
  have heq : (fun p : I×(TwoKinkPlumbing.LocalPatches sign ⊕ TwoKinkPorts.Outside)=>
      homotopyFun sign (p.1,adjunctionMk (TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort p.2))=
      (Sum.elim
        (fun p : I×TwoKinkPlumbing.LocalPatches sign=>TwoKinkPlumbing.localsInclusion sign (localsHomotopy sign p))
        (fun p : I×TwoKinkPorts.Outside=>TwoKinkPlumbing.outsideInclusion sign (outsideHomotopy p))) ∘
      Homeomorph.prodSumDistrib := by
    funext p
    rcases p with ⟨t,x|x⟩ <;> rfl
  rw [heq]
  exact (Continuous.sumElim
    ((TwoKinkPlumbing.isClosedEmbedding_localsInclusion sign).continuous.comp (continuous_localsHomotopy sign))
    ((TwoKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp continuous_outsideHomotopy)).comp
      Homeomorph.prodSumDistrib.continuous

theorem homotopyFun_local (sign : Bool→Bool) (t : I) (k : Bool) (p : GlobalSelfPlumbing.LocalPatch (sign k)) :
    homotopyFun sign (t,TwoKinkPlumbing.localInclusion sign k p)=
      TwoKinkPlumbing.localInclusion sign k (GlobalPlumbingRetraction.localHomotopy (sign k) (t,p)) := rfl

theorem homotopyFun_outside (sign : Bool→Bool) (t : I) (p : TwoKinkPorts.Outside) :
    homotopyFun sign (t,TwoKinkPlumbing.outsideInclusion sign p)=
      TwoKinkPlumbing.outsideInclusion sign (outsideHomotopy (t,p)) := rfl

/-- The complete retained outer product mark keeps its base coordinate
and undergoes exactly the prescribed normal contraction. -/
theorem homotopyFun_outerMark (sign : Bool→Bool) (t : I) (p : OuterTorus) :
    homotopyFun sign (t,TwoKinkPlumbing.outerMark sign p)=
      TwoKinkPlumbing.outerMark sign (p.1,GlobalPlumbingRetraction.normalContraction t p.2) := rfl

theorem homotopyFun_zero (sign : Bool→Bool) (p : TwoKinkPlumbing.Space sign) : homotopyFun sign (0,p)=p := by
  induction p using Quot.ind with
  | mk p=>
    cases p with
    | inl p=>
      rcases p with ⟨k,p⟩
      change TwoKinkPlumbing.localInclusion sign k (GlobalPlumbingRetraction.localHomotopy (sign k) (0,p))=
        TwoKinkPlumbing.localInclusion sign k p
      rw [GlobalPlumbingRetraction.localHomotopy_zero]
    | inr p=>
      change TwoKinkPlumbing.outsideInclusion sign (outsideHomotopy (0,p))=TwoKinkPlumbing.outsideInclusion sign p
      have he : outsideHomotopy (0,p)=p := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          simp [outsideHomotopy,GlobalPlumbingRetraction.normalContraction]
      rw [he]

theorem homotopyFun_one_mem_core (sign : Bool→Bool) (p : TwoKinkPlumbing.Space sign) :
    homotopyFun sign (1,p)∈coreSet sign := by
  induction p using Quot.ind with
  | mk p=>
    cases p with
    | inl p=>
      rcases p with ⟨k,p⟩
      exact Or.inr ⟨⟨k,GlobalPlumbingRetraction.localHomotopy (sign k) (1,p)⟩,
        GlobalPlumbingRetraction.localHomotopy_one_mem_axes (sign k) p,rfl⟩
    | inr p=>
      refine Or.inl ⟨outsideHomotopy (1,p),?_,rfl⟩
      change (1-(1:ℝ)) • (p.2:Plane)=0
      simp

theorem homotopyFun_fixed (sign : Bool→Bool) (t : I) (p : TwoKinkPlumbing.Space sign)
    (hp : p∈coreSet sign) : homotopyFun sign (t,p)=p := by
  rcases hp with ⟨x,hx,rfl⟩|⟨⟨k,x⟩,hx,rfl⟩
  · rw [homotopyFun_outside]
    apply congrArg (TwoKinkPlumbing.outsideInclusion sign)
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1-(t:ℝ)) • (x.2:Plane)=(x.2:Plane)
      rw [hx,smul_zero]
  · change homotopyFun sign (t,TwoKinkPlumbing.localInclusion sign k x)=TwoKinkPlumbing.localInclusion sign k x
    rw [homotopyFun_local,GlobalPlumbingRetraction.localHomotopy_fixed (sign k) t x hx]

def strongDeformationRetractCore (sign : Bool→Bool) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract (coreSet sign) where
  retraction := ⟨fun p=>⟨homotopyFun sign (1,p),homotopyFun_one_mem_core sign p⟩,
    ((continuous_homotopyFun sign).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  homotopy := {
    toHomotopy := {
      toFun := homotopyFun sign
      continuous_toFun := continuous_homotopyFun sign
      map_zero_left := homotopyFun_zero sign
      map_one_left := fun _=>rfl
    }
    prop' := homotopyFun_fixed sign
  }

/-- This is the actual constructed disk image, not a supplied abstract spine. -/
def strongDeformationRetractActualCore (sign : Bool→Bool) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract (range (TwoKinkCore.coreDisk sign)) := by
  rw [range_coreDisk]
  exact strongDeformationRetractCore sign

theorem homotopyFun_actualCore (sign : Bool→Bool) (t : I) (x : TwoKinkCore.SourceDisk) :
    homotopyFun sign (t,TwoKinkCore.coreDisk sign x)=TwoKinkCore.coreDisk sign x := by
  apply homotopyFun_fixed
  rw [←range_coreDisk]
  exact mem_range_self x

def homotopyEquivActualCore (sign : Bool→Bool) :
    TwoKinkPlumbing.Space sign ≃ₕ range (TwoKinkCore.coreDisk sign) :=
  (strongDeformationRetractActualCore sign).toHomotopyEquiv
end Poincare4D.TwoKinkRetraction
