import Poincare4D.FiniteKinkQuotient
import Poincare4D.GlobalPlumbingRetraction

/-! The actual local axes homotopies and outside normal contraction descend
jointly through all 2*n ports of the actual finite-kink quotient, including n=0. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkRetraction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane Torus)
variable {n : ℕ}

def outsideZero (n : ℕ) : Set (FiniteKinkPorts.Outside n) := {p | (p.2 : Plane)=0}
def localAxes (sign : Fin n→Bool) : Set (FiniteKinkPlumbing.LocalPatches sign) :=
  {p | p.2∈GlobalPlumbingCore.localAxes (sign p.1)}

def coreSet (sign : Fin n→Bool) : Set (FiniteKinkPlumbing.Space sign) :=
  FiniteKinkPlumbing.outsideInclusion sign '' outsideZero n ∪
    FiniteKinkPlumbing.localsInclusion sign '' localAxes sign

def traceContraction (t : I) (a : FiniteKinkPorts.Trace n) : FiniteKinkPorts.Trace n :=
  ⟨a.1,GlobalPlumbingRetraction.portContraction t a.2⟩

def outsideHomotopy (n : ℕ) (p : I×FiniteKinkPorts.Outside n) : FiniteKinkPorts.Outside n :=
  (p.2.1,GlobalPlumbingRetraction.normalContraction p.1 p.2.2)

theorem continuous_outsideHomotopy (n : ℕ) : Continuous (outsideHomotopy n) :=
  (continuous_fst.comp continuous_snd).prodMk
    (GlobalPlumbingRetraction.continuous_normalContraction.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem outsideHomotopy_port (t : I) (a : FiniteKinkPorts.Trace n) :
    outsideHomotopy n (t,FiniteKinkPorts.outsidePort a)=FiniteKinkPorts.outsidePort (traceContraction t a) := rfl

def localsHomotopy (sign : Fin n→Bool) (p : I×FiniteKinkPlumbing.LocalPatches sign) :
    FiniteKinkPlumbing.LocalPatches sign :=
  ⟨p.2.1,GlobalPlumbingRetraction.localHomotopy (sign p.2.1) (p.1,p.2.2)⟩

theorem continuous_localsHomotopy (sign : Fin n→Bool) : Continuous (localsHomotopy sign) := by
  let e : I×FiniteKinkPlumbing.LocalPatches sign ≃ₜ
      Σk,GlobalSelfPlumbing.LocalPatch (sign k)×I :=
    (Homeomorph.prodComm _ _).trans (Homeomorph.sigmaProdDistrib (X:=fun k=>GlobalSelfPlumbing.LocalPatch (sign k)) (Y:=I))
  have hg : Continuous (fun p : Σk,GlobalSelfPlumbing.LocalPatch (sign k)×I=>
      (⟨p.1,GlobalPlumbingRetraction.localHomotopy (sign p.1) (p.2.2,p.2.1)⟩ : FiniteKinkPlumbing.LocalPatches sign)) := by
    apply continuous_sigma
    intro k
    exact continuous_sigmaMk.comp
      ((GlobalPlumbingRetraction.continuous_localHomotopy (sign k)).comp continuous_swap)
  exact hg.comp e.continuous

theorem localsHomotopy_port (sign : Fin n→Bool) (t : I) (a : FiniteKinkPorts.Trace n) :
    localsHomotopy sign (t,FiniteKinkPlumbing.localPorts sign a)=
      FiniteKinkPlumbing.localPorts sign (traceContraction t a) := by
  apply congrArg (Sigma.mk a.1.1)
  exact GlobalPlumbingRetraction.localHomotopy_port (sign a.1.1) t (a.1.2,a.2)

private def homotopyRep (sign : Fin n→Bool) (t : I) :
    FiniteKinkPlumbing.LocalPatches sign ⊕ FiniteKinkPorts.Outside n→FiniteKinkPlumbing.Space sign :=
  Sum.elim (fun x=>FiniteKinkPlumbing.localsInclusion sign (localsHomotopy sign (t,x)))
    (fun x=>FiniteKinkPlumbing.outsideInclusion sign (outsideHomotopy n (t,x)))

private theorem homotopyRep_rel (sign : Fin n→Bool) (t : I)
    (x y : FiniteKinkPlumbing.LocalPatches sign ⊕ FiniteKinkPorts.Outside n)
    (h : adjunctionRel (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort x y) :
    homotopyRep sign t x=homotopyRep sign t y := by
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · change FiniteKinkPlumbing.localsInclusion sign (localsHomotopy sign (t,FiniteKinkPlumbing.localPorts sign a))=
      FiniteKinkPlumbing.outsideInclusion sign (outsideHomotopy n (t,FiniteKinkPorts.outsidePort a))
    rw [localsHomotopy_port,outsideHomotopy_port]
    exact FiniteKinkPlumbing.port_coherence sign (traceContraction t a)
  · change FiniteKinkPlumbing.outsideInclusion sign (outsideHomotopy n (t,FiniteKinkPorts.outsidePort a))=
      FiniteKinkPlumbing.localsInclusion sign (localsHomotopy sign (t,FiniteKinkPlumbing.localPorts sign a))
    rw [localsHomotopy_port,outsideHomotopy_port]
    exact (FiniteKinkPlumbing.port_coherence sign (traceContraction t a)).symm

def homotopyFun (sign : Fin n→Bool) (p : I×FiniteKinkPlumbing.Space sign) : FiniteKinkPlumbing.Space sign :=
  Quot.lift (homotopyRep sign p.1) (homotopyRep_rel sign p.1) p.2

theorem continuous_homotopyFun (sign : Fin n→Bool) : Continuous (homotopyFun sign) := by
  apply (isQuotientMap_adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort).continuous_lift_prod_right
  have heq : (fun p : I×(FiniteKinkPlumbing.LocalPatches sign ⊕ FiniteKinkPorts.Outside n)=>
      homotopyFun sign (p.1,adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort p.2))=
      (Sum.elim
        (fun p : I×FiniteKinkPlumbing.LocalPatches sign=>FiniteKinkPlumbing.localsInclusion sign (localsHomotopy sign p))
        (fun p : I×FiniteKinkPorts.Outside n=>FiniteKinkPlumbing.outsideInclusion sign (outsideHomotopy n p))) ∘
      Homeomorph.prodSumDistrib := by
    funext p
    rcases p with ⟨t,x|x⟩ <;> rfl
  rw [heq]
  exact (Continuous.sumElim
    ((FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).continuous.comp (continuous_localsHomotopy sign))
    ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp (continuous_outsideHomotopy n))).comp
      Homeomorph.prodSumDistrib.continuous

theorem homotopyFun_local (sign : Fin n→Bool) (t : I) (k : Fin n) (p : GlobalSelfPlumbing.LocalPatch (sign k)) :
    homotopyFun sign (t,FiniteKinkPlumbing.localInclusion sign k p)=
      FiniteKinkPlumbing.localInclusion sign k (GlobalPlumbingRetraction.localHomotopy (sign k) (t,p)) := rfl

theorem homotopyFun_outside (sign : Fin n→Bool) (t : I) (p : FiniteKinkPorts.Outside n) :
    homotopyFun sign (t,FiniteKinkPlumbing.outsideInclusion sign p)=
      FiniteKinkPlumbing.outsideInclusion sign (outsideHomotopy n (t,p)) := rfl

/-- The complete retained outer product mark keeps its base coordinate
and undergoes exactly the prescribed normal contraction. -/
theorem homotopyFun_outerMark (sign : Fin n→Bool) (t : I) (p : FiniteKinkPorts.OuterTorus n) :
    homotopyFun sign (t,FiniteKinkPlumbing.outerMark sign p)=
      FiniteKinkPlumbing.outerMark sign (p.1,GlobalPlumbingRetraction.normalContraction t p.2) := rfl

theorem homotopyFun_zero (sign : Fin n→Bool) (p : FiniteKinkPlumbing.Space sign) : homotopyFun sign (0,p)=p := by
  induction p using Quot.ind with
  | mk p=>
    cases p with
    | inl p=>
      rcases p with ⟨k,p⟩
      change FiniteKinkPlumbing.localInclusion sign k (GlobalPlumbingRetraction.localHomotopy (sign k) (0,p))=
        FiniteKinkPlumbing.localInclusion sign k p
      rw [GlobalPlumbingRetraction.localHomotopy_zero]
    | inr p=>
      change FiniteKinkPlumbing.outsideInclusion sign (outsideHomotopy n (0,p))=FiniteKinkPlumbing.outsideInclusion sign p
      have he : outsideHomotopy n (0,p)=p := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          simp [outsideHomotopy,GlobalPlumbingRetraction.normalContraction]
      rw [he]

theorem homotopyFun_one_mem_core (sign : Fin n→Bool) (p : FiniteKinkPlumbing.Space sign) :
    homotopyFun sign (1,p)∈coreSet sign := by
  induction p using Quot.ind with
  | mk p=>
    cases p with
    | inl p=>
      rcases p with ⟨k,p⟩
      exact Or.inr ⟨⟨k,GlobalPlumbingRetraction.localHomotopy (sign k) (1,p)⟩,
        GlobalPlumbingRetraction.localHomotopy_one_mem_axes (sign k) p,rfl⟩
    | inr p=>
      refine Or.inl ⟨outsideHomotopy n (1,p),?_,rfl⟩
      change (1-(1:ℝ)) • (p.2:Plane)=0
      simp

theorem homotopyFun_fixed (sign : Fin n→Bool) (t : I) (p : FiniteKinkPlumbing.Space sign)
    (hp : p∈coreSet sign) : homotopyFun sign (t,p)=p := by
  rcases hp with ⟨x,hx,rfl⟩|⟨⟨k,x⟩,hx,rfl⟩
  · rw [homotopyFun_outside]
    apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1-(t:ℝ)) • (x.2:Plane)=(x.2:Plane)
      rw [hx,smul_zero]
  · change homotopyFun sign (t,FiniteKinkPlumbing.localInclusion sign k x)=FiniteKinkPlumbing.localInclusion sign k x
    rw [homotopyFun_local,GlobalPlumbingRetraction.localHomotopy_fixed (sign k) t x hx]

def strongDeformationRetractCore (sign : Fin n→Bool) :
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

end Poincare4D.FiniteKinkRetraction
