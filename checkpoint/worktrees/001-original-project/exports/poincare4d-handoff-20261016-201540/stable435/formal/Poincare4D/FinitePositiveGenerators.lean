import Poincare4D.FinitePinchedGenerators
import Poincare4D.FiniteKinkCoreCircles

/-! Each computed free letter is a connector conjugate of the prescribed
positive true-to-false core circle, with an exact based path-class formula. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteKinkFundamentalGroup
open Set Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology FiniteKinkCoreGraph

section CircleClasses
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]

def circleBasedLoop (c:C(loopCircle,X)) {x:X} (β:Path x (c 0)) : Path x x :=
  (β.trans (TwoKinkFundamentalGroup.standardCircleLoop.map c.continuous)).trans β.symm

def circleBasedClass (c:C(loopCircle,X)) {x:X} (β:Path x (c 0)) : FundamentalGroup X x :=
  FundamentalGroup.fromPath ⟦circleBasedLoop c β⟧

theorem circleBasedClass_factor (c:C(loopCircle,X)) {x:X} (β:Path x (c 0)) :
    fundamentalGroupChangeBasepoint β
      (FundamentalGroup.mapOfEq c rfl (FundamentalGroup.fromPath ⟦TwoKinkFundamentalGroup.standardCircleLoop⟧))=
        circleBasedClass c β := by
  rw [FundamentalGroup.mapOfEq_apply,fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  rfl

theorem circleBasedClass_map (f:C(X,Y)) (c:C(loopCircle,X)) {x:X} (β:Path x (c 0)) :
    FundamentalGroup.mapOfEq f rfl (circleBasedClass c β)=circleBasedClass (f.comp c) (β.map f.continuous) := by
  rw [FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk ((circleBasedLoop c β).map f.continuous)=
    Path.Homotopic.Quotient.mk (circleBasedLoop (f.comp c) (β.map f.continuous))
  congr 1
  simp only [circleBasedLoop,Path.map_trans,Path.map_symm]
  congr 2

theorem circleBasedClass_rebase (c:C(loopCircle,X)) {x y:X} (β:Path x (c 0)) (γ:Path y x) :
    fundamentalGroupChangeBasepoint γ (circleBasedClass c β)=circleBasedClass c (γ.trans β) := by
  rw [fundamentalGroupChangeBasepoint_apply]
  apply CategoryTheory.End.ext
  change ((Path.Homotopic.Quotient.mk γ).trans
      (Path.Homotopic.Quotient.mk (circleBasedLoop c β))).trans
      (Path.Homotopic.Quotient.mk γ.symm)=Path.Homotopic.Quotient.mk (circleBasedLoop c (γ.trans β))
  simp only [circleBasedLoop,Path.trans_symm,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- Changing only the displayed circle map transports the actual endpoint
of its connector; it does not discard the basepoint. -/
theorem circleBasedClass_congr (c d:C(loopCircle,X)) (h:c=d) {x:X} (β:Path x (c 0)) :
    circleBasedClass c β=circleBasedClass d (β.cast rfl (congrArg (fun f:C(loopCircle,X)=>f 0) h).symm) := by
  subst d
  rfl
end CircleClasses

def forwardAmbient (n:ℕ) : C(PinchedInterval n,PinchedInterval (n+1)) :=
  (leftToAmbient n).comp (prefixForward n)

theorem prefixClamp_parameterPoint (n:ℕ) (k:Fin n) (t:I) :
    prefixClamp n (parameterPoint n k t:ℝ)=(parameterPoint n k t:ℝ) := by
  apply prefixClamp_of_mem
  refine ⟨(parameterPoint n k t).2.1,?_⟩
  have hk:(k:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show k.val+1≤n from k.2)
  change 4*(k:ℝ)-1+2*(t:ℝ)≤4*(n:ℝ)-2
  linarith [t.2.2]

theorem forwardAmbient_circle (n:ℕ) (k:Fin n) :
    (forwardAmbient n).comp (pinchedCircle n k)=pinchedCircle (n+1) k.castSucc := by
  ext z
  obtain ⟨t,rfl⟩:=unitInterval_to_loopCircle_surjective z
  change forwardAmbient n (pinchedCircle n k ((t:ℝ):loopCircle))=
    pinchedCircle (n+1) k.castSucc ((t:ℝ):loopCircle)
  rw [pinchedCircle_interval,pinchedCircle_interval]
  change quotientMap (n+1) (prefixForwardPoint n (parameterPoint n k t))=
    quotientMap (n+1) (parameterPoint (n+1) k.castSucc t)
  congr 1
  apply Subtype.ext
  exact prefixClamp_parameterPoint n k t

theorem rightToAmbient_circle (n:ℕ) :
    (rightToAmbient n).comp (lastCircle n)=pinchedCircle (n+1) (Fin.last n) := rfl

/-- The actual free-letter classes are positive canonical circles with
connectors constructed from the proved cover. This existential is proved
by the full finite van Kampen recursion, not supplied as generation data. -/
theorem generator_positive_circle : ∀(n:ℕ)(k:Fin n),
    ∃β:Path (basepoint n) (pinchedCircle n k 0),
      freeGroupEquivPinched n (FreeGroup.of k)=circleBasedClass (pinchedCircle n k) β
  | 0,k=>Fin.elim0 k
  | n+1,k=>by
      refine Fin.lastCases ?_ (fun j=>?_) k
      · let β:Path (basepoint (n+1)) (pinchedCircle (n+1) (Fin.last n) 0):=
          (ambientConnector n).trans ((lastConnector n).map (rightToAmbient n).continuous)
        refine ⟨β,?_⟩
        change recursionStep n (freeGroupEquivPinched n) (FreeGroup.of (Fin.last n))=_
        rw [recursionStep_last]
        have he:lastFactorEquiv n (FundamentalGroup.fromPath ⟦TwoKinkFundamentalGroup.standardCircleLoop⟧)=
            circleBasedClass (lastCircle n) (lastConnector n) := circleBasedClass_factor _ _
        rw [he]
        exact (congrArg (fundamentalGroupChangeBasepoint (ambientConnector n))
          (circleBasedClass_map (rightToAmbient n) (lastCircle n) (lastConnector n))).trans
          (circleBasedClass_rebase _ _ (ambientConnector n))
      · obtain ⟨β,hβ⟩:=generator_positive_circle n j
        let c:C(loopCircle,PinchedInterval (n+1)) :=
          (leftToAmbient n).comp ((prefixForward n).comp (pinchedCircle n j))
        have hc:c=pinchedCircle (n+1) j.castSucc := forwardAmbient_circle n j
        let β':Path (basepoint (n+1)) (c 0):=
          (ambientConnector n).trans
            (((prefixConnector n).trans (β.map (prefixForward n).continuous)).map (leftToAmbient n).continuous)
        refine ⟨β'.cast rfl (congrArg (fun f:C(loopCircle,PinchedInterval (n+1))=>f 0) hc).symm,?_⟩
        change recursionStep n (freeGroupEquivPinched n) (FreeGroup.of j.castSucc)=_
        rw [recursionStep_castSucc,hβ]
        have he:prefixFactorEquiv n (circleBasedClass (pinchedCircle n j) β)=
            circleBasedClass ((prefixForward n).comp (pinchedCircle n j))
              ((prefixConnector n).trans (β.map (prefixForward n).continuous)) := by
          change fundamentalGroupChangeBasepoint (prefixConnector n)
            (FundamentalGroup.mapOfEq (prefixForward n) rfl (circleBasedClass (pinchedCircle n j) β))=_
          rw [circleBasedClass_map,circleBasedClass_rebase]
        rw [he]
        refine (congrArg (fundamentalGroupChangeBasepoint (ambientConnector n))
          (circleBasedClass_map (leftToAmbient n) ((prefixForward n).comp (pinchedCircle n j))
            ((prefixConnector n).trans (β.map (prefixForward n).continuous)))).trans ?_
        rw [circleBasedClass_rebase]
        exact circleBasedClass_congr c _ hc β'

/-- A fixed actual connector witnessing the computed positive basis. -/
def positiveConnector (n:ℕ) (k:Fin n) : Path (basepoint n) (pinchedCircle n k 0) :=
  (generator_positive_circle n k).choose

def positiveBasedLoop (n:ℕ) (k:Fin n) : Path (basepoint n) (basepoint n) :=
  circleBasedLoop (pinchedCircle n k) (positiveConnector n k)

theorem freeGroupEquivPinched_positive_loop (n:ℕ) (k:Fin n) :
    freeGroupEquivPinched n (FreeGroup.of k)=FundamentalGroup.fromPath ⟦positiveBasedLoop n k⟧ :=
  (generator_positive_circle n k).choose_spec

theorem axisInclusion_parameterPoint {n:ℕ} (k:Fin n) (t:I) :
    axisInclusion n (parameterPoint n k t)=FiniteKinkCoreCircles.connector k t := by
  apply Subtype.ext
  exact (FiniteKinkCoreCircles.connector_coe k t).symm

/-- Equality of the entire circle maps, including parameter and direction. -/
theorem actual_circle_factorization {n:ℕ} (sign:Fin n→Bool) (k:Fin n) :
    (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun.comp (pinchedCircle n k)=
      FiniteKinkCoreCircles.circleMap sign k := by
  ext z
  obtain ⟨t,rfl⟩:=unitInterval_to_loopCircle_surjective z
  change (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun
    (pinchedCircle n k ((t:ℝ):loopCircle))=FiniteKinkCoreCircles.circleMap sign k ((t:ℝ):loopCircle)
  rw [pinchedCircle_interval]
  change (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun
    (Quotient.mk (intervalSetoid n) (parameterPoint n k t))=_
  rw [FiniteKinkHomotopyType.inverse_quotient_mk,FiniteKinkCoreCircles.circleMap_interval,axisInclusion_parameterPoint]

/-- The connector ends at the actual previously constructed core circle;
the endpoint equality is transported along the proved whole-map formula. -/
def actualPositiveConnector {n:ℕ} (sign:Fin n→Bool) (k:Fin n) :
    Path (actualBasepoint sign) (FiniteKinkCoreCircles.circleMap sign k 0) :=
  ((positiveConnector n k).map
    (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun.continuous).cast rfl
    (congrArg (fun f:C(loopCircle,FiniteKinkPlumbing.Space sign)=>f 0)
      (actual_circle_factorization sign k)).symm

/-- Exact based conjugation of the actual positive canonical circle. -/
theorem freeGroupEquivActual_positive_circle {n:ℕ} (sign:Fin n→Bool) (k:Fin n) :
    freeGroupEquivActual sign (FreeGroup.of k)=
      circleBasedClass (FiniteKinkCoreCircles.circleMap sign k) (actualPositiveConnector sign k) := by
  change FundamentalGroup.mapOfEq
    (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun rfl
    (freeGroupEquivPinched n (FreeGroup.of k))=_
  have he:freeGroupEquivPinched n (FreeGroup.of k)=circleBasedClass (pinchedCircle n k) (positiveConnector n k) :=
    (generator_positive_circle n k).choose_spec
  rw [he]
  exact (circleBasedClass_map
    (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun
    (pinchedCircle n k) (positiveConnector n k)).trans
    (circleBasedClass_congr _ _ (actual_circle_factorization sign k) _)

def canonicalActualBasedLoop {n:ℕ} (sign:Fin n→Bool) (k:Fin n) :
    Path (actualBasepoint sign) (actualBasepoint sign) :=
  circleBasedLoop (FiniteKinkCoreCircles.circleMap sign k) (actualPositiveConnector sign k)

theorem freeGroupEquivActual_canonical_based_loop {n:ℕ} (sign:Fin n→Bool) (k:Fin n) :
    freeGroupEquivActual sign (FreeGroup.of k)=FundamentalGroup.fromPath ⟦canonicalActualBasedLoop sign k⟧ :=
  freeGroupEquivActual_positive_circle sign k

def actualPositiveBasedLoop {n:ℕ} (sign:Fin n→Bool) (k:Fin n) :
    Path (actualBasepoint sign) (actualBasepoint sign) :=
  (positiveBasedLoop n k).map (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun.continuous

/-- Each free letter is based at the actual core value at real coordinate zero,
and its displayed middle circle has exactly the positive core parameter. -/
theorem freeGroupEquivActual_positive_loop {n:ℕ} (sign:Fin n→Bool) (k:Fin n) :
    freeGroupEquivActual sign (FreeGroup.of k)=FundamentalGroup.fromPath ⟦actualPositiveBasedLoop sign k⟧ := by
  change FundamentalGroup.mapOfEq
    (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun rfl
    (freeGroupEquivPinched n (FreeGroup.of k))=_
  rw [freeGroupEquivPinched_positive_loop,FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  rfl

theorem actual_positive_middle_arc {n:ℕ} (sign:Fin n→Bool) (k:Fin n) (t:I) :
    (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun
      (pinchedCircle n k (TwoKinkFundamentalGroup.standardCircleLoop t))=
        FiniteKinkCoreCircles.loopPath sign k t := by
  have he:=congrArg (fun f:C(loopCircle,FiniteKinkPlumbing.Space sign)=>f ((t:ℝ):loopCircle))
    (actual_circle_factorization sign k)
  exact he.trans (FiniteKinkCoreCircles.circleMap_interval sign k t)
end Poincare4D.FiniteKinkFundamentalGroup
