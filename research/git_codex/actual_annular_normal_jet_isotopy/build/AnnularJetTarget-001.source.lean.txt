import NativeNormalJetCore
import ZeroFamilyRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAnnularNormalJetIsotopy
open Set Function Metric Topology
open scoped ContDiff
open ActualUniformZeroFamilyRoom

def normalBlock (f : ℂ × ℂ → ℂ × ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    ((fderiv ℝ f (z,0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))

def tangentialBlock (f : ℂ × ℂ → ℂ × ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
    ((fderiv ℝ f (z,0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))

def fibreNormalJet (f : ℂ × ℂ → ℂ × ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1,normalBlock f p.1 p.2)

/-- A literal native family; its normal loop A is unchanged at every time.
No contraction of that GL2 loop or zero-framing assertion is made. -/
def annularJetFamily (f : ℂ × ℂ → ℂ × ℂ)
    (q : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  (1-q.1) • fibreNormalJet f q.2+q.1 • f q.2

def triangularJet (f : ℂ × ℂ → ℂ × ℂ) (t : ℝ) (z : ℂ) :
    (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  ((ContinuousLinearMap.fst ℝ ℂ ℂ)+
    t • ((tangentialBlock f z).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).prod
    ((normalBlock f z).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

structure AnnularNormalJetData (f : ℂ × ℂ → ℂ × ℂ)
    (O : Set ℂ) (rho : ℝ) (S : Set ℂ) (V : Set (ℂ × ℂ)) where
  normal_invertible : ∀ z∈O,(normalBlock f z).IsInvertible
  joint_smooth : ContDiffOn ℝ ∞ (annularJetFamily f)
    (univ ×ˢ (O ×ˢ ball (0:ℂ) rho))
  zero : ∀ t : ℝ,∀ z∈O,annularJetFamily f (t,(z,0))=(z,0)
  initial : ∀ p,annularJetFamily f (0,p)=fibreNormalJet f p
  terminal : ∀ p,annularJetFamily f (1,p)=f p
  native_jet : ∀ t : ℝ,∀ z∈O,
    fderiv ℝ (fun p => annularJetFamily f (t,p)) (z,0)=triangularJet f t z
  jet_invertible : ∀ t : ℝ,∀ z∈O,
    (fderiv ℝ (fun p => annularJetFamily f (t,p)) (z,0)).IsInvertible
  room : UniformZeroFamilyRoom (annularJetFamily f) O rho S V

/-- Input is only the actual zero-fixed native map on an OPEN base and its
native derivative. Successful isotopies/rooms/normal frames are outputs. -/
def annularNormalJetTarget : Prop :=
  ∀ (f : ℂ × ℂ → ℂ × ℂ) (O : Set ℂ) (rho : ℝ)
    (S : Set ℂ) (V : Set (ℂ × ℂ)),
    IsOpen O → 0<rho →
    ContDiffOn ℝ ∞ f (O ×ˢ ball (0:ℂ) rho) →
    (∀ z∈O,f (z,0)=(z,0)) →
    (∀ z∈O,(fderiv ℝ f (z,0)).IsInvertible) →
    IsCompact S → S⊆O → IsOpen V →
    (fun z : ℂ => (z,(0:ℂ))) '' S⊆V →
    Nonempty (AnnularNormalJetData f O rho S V)

end Poincare4D.ActualAnnularNormalJetIsotopy
#print axioms Poincare4D.ActualAnnularNormalJetIsotopy.annularNormalJetTarget
