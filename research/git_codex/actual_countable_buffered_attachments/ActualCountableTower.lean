import ActualBufferedFiniteAttachment

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CountableBufferedAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology.Morse HCAllStrataCriticalValueContract
open NativeComparisonTransport BufferedFiniteCriticalAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Explicit original Morse supplier data, NOT a desired tower or compatibility
certificate. Existing global regular-level and JointFamily producers supply
this vocabulary; their original-W adapter is a separate registered obligation. -/
structure MorseInputs (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) where
  level : ℕ→ℝ
  buffer : ℕ→ℝ
  lower : ∀n, level n<buffer n
  upper : ∀n, buffer n<level (n+1)
  cofinal : ∀c : ℝ, ∃n, c<level n
  neighborhood : Set (CappedCylinder (U:Set P))
  family : ∀n, JointFamily U g f₀ f₁ (buffer n) (level (n+1)) neighborhood
  ends : ∀n, RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁)
    (u:=buffer n) (v:=level (n+1))
  regular : ∀n x, g x∈Icc (level n) (buffer n) → ¬IsCriticalPointAt nativeModel g x
  bottom_regular : ∀n x, f₀ x∈Icc (level n) (buffer n) →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x
  top_regular : ∀n x, f₁ x∈Icc (level n) (buffer n) →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x

namespace MorseInputs
variable (A : MorseInputs U g f₀ f₁)
theorem level_strictMono : StrictMono A.level :=
  strictMono_nat_of_lt_succ (fun n => (A.lower n).trans (A.upper n))
end MorseInputs

/-- An actual already realized source together with independent original end
provenance sets. No desired future transition is included in this structure. -/
structure Stage (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (c : ℝ) where
  carrier : Type
  topology : TopologicalSpace carrier
  homeo : @Homeomorph carrier (SublevelSpace g c) topology inferInstance
  bottomTrace : Set carrier
  topTrace : Set carrier
  ends : ∀x, ((homeo x).val∈range (bottom (U:Set P)) ↔ x∈bottomTrace) ∧
    ((homeo x).val∈range (top (U:Set P)) ↔ x∈topTrace)
attribute [instance] Stage.topology

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.isManifold_capped
variable (A : MorseInputs U g f₀ f₁)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
  (hsub : ∀c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤c})
  (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
  (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)

/-- The SAME actual buffered finite producer, now applied to the actual
previous source's known realization. No desired next map is supplied. -/
def nextData (n : ℕ) (S : Stage U g (A.level n)) :
    BufferedFiniteData (A.family n) (A.level n) S.homeo :=
  actualBufferedFiniteData (A.family n) (A.ends n) (A.level n) (A.lower n) (A.upper n)
    hg hsub hbottom htop (A.regular n) (A.bottom_regular n) (A.top_regular n) S.homeo

def initial : Stage U g (A.level 0) where
  carrier := SublevelSpace g (A.level 0)
  topology := inferInstance
  homeo := Homeomorph.refl _
  bottomTrace := {x | x.val∈range (bottom (U:Set P))}
  topTrace := {x | x.val∈range (top (U:Set P))}
  ends := fun _ => ⟨Iff.rfl,Iff.rfl⟩

def nextStage (n : ℕ) (S : Stage U g (A.level n)) : Stage U g (A.level (n+1)) :=
  let B := nextData A hg hsub hbottom htop n S
  { carrier := B.model
    topology := inferInstance
    homeo := B.homeomorph
    bottomTrace := B.bottomTrace
    topTrace := B.topTrace
    ends := B.homeomorph_ends }

/-- Explicit Nat.rec of genuine SOURCE attachments. In particular a regular
critical-free step STILL adds its entire regular product collar. -/
def stages (n : ℕ) : Stage U g (A.level n) :=
  Nat.rec (motive := fun n => Stage U g (A.level n)) (initial A)
    (fun n S => nextStage A hg hsub hbottom htop n S) n

/-- This transition is the actual producer's literal collar and complete-cell
lower-copy recursion. It is not defined by the next homeomorphism's inverse. -/
def transition (n : ℕ) :
    (stages A hg hsub hbottom htop n).carrier→(stages A hg hsub hbottom htop (n+1)).carrier :=
  (nextData A hg hsub hbottom htop n (stages A hg hsub hbottom htop n)).transition

theorem transition_point (n : ℕ) (x : (stages A hg hsub hbottom htop n).carrier) :
    ((stages A hg hsub hbottom htop (n+1)).homeo
      (transition A hg hsub hbottom htop n x)).val=
        ((stages A hg hsub hbottom htop n).homeo x).val :=
  (nextData A hg hsub hbottom htop n (stages A hg hsub hbottom htop n)).transition_point x

theorem transition_closedEmbedding (n : ℕ) :
    Topology.IsClosedEmbedding (transition A hg hsub hbottom htop n) :=
  (nextData A hg hsub hbottom htop n (stages A hg hsub hbottom htop n)).transition_closedEmbedding
    (hsub (A.level n))

theorem stage_ends (n : ℕ) (x : (stages A hg hsub hbottom htop n).carrier) :
    (((stages A hg hsub hbottom htop n).homeo x).val∈range (bottom (U:Set P)) ↔
      x∈(stages A hg hsub hbottom htop n).bottomTrace) ∧
    (((stages A hg hsub hbottom htop n).homeo x).val∈range (top (U:Set P)) ↔
      x∈(stages A hg hsub hbottom htop n).topTrace) :=
  (stages A hg hsub hbottom htop n).ends x

theorem stage_nonempty_iff (n : ℕ) :
    Nonempty (stages A hg hsub hbottom htop n).carrier ↔
      Nonempty (SublevelSpace g (A.level n)) := by
  let H := (stages A hg hsub hbottom htop n).homeo
  exact ⟨fun ⟨x⟩ => ⟨H x⟩,fun ⟨x⟩ => ⟨H.symm x⟩⟩

/-- Every stage has a real resident from an explicitly genuine original seed
point below the first level. No nonemptiness is manufactured when r0 is too low. -/
theorem every_stage_resident (x₀ : CappedCylinder (U:Set P))
    (hx₀ : g x₀≤A.level 0) (n : ℕ) :
    Nonempty (stages A hg hsub hbottom htop n).carrier :=
  ⟨(stages A hg hsub hbottom htop n).homeo.symm
    ⟨x₀,hx₀.trans (A.level_strictMono.monotone (Nat.zero_le n))⟩⟩

theorem next_source (n : ℕ) :
    (stages A hg hsub hbottom htop (n+1)).carrier=
      (nextData A hg hsub hbottom htop n (stages A hg hsub hbottom htop n)).model := rfl

theorem next_bottomTrace (n : ℕ) :
    (stages A hg hsub hbottom htop (n+1)).bottomTrace=
      (nextData A hg hsub hbottom htop n (stages A hg hsub hbottom htop n)).bottomTrace := rfl

theorem next_topTrace (n : ℕ) :
    (stages A hg hsub hbottom htop (n+1)).topTrace=
      (nextData A hg hsub hbottom htop n (stages A hg hsub hbottom htop n)).topTrace := rfl

end Poincare4D.CountableBufferedAttachments
