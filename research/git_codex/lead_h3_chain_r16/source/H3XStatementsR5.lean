import H345LeavesR3

/-! R5 phase contracts on the compiled master R3 export. The chosen raw middle,
sheet orientations and its H3a witness precede IDENT. The H3c and H3d outputs
remain indexed by these data, and the passed presentation is a separate output. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5PortBridge H3 H345

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

structure AnchoredH3Input (seed : OriginalRealization U) (labels : Diagram106Labels) where
  O : AnchoredOutput seed
  read : H2Read O labels
  draft : H345.R3.ExportDraft read.blueprint
  middle : MiddleLeaf read.blueprint
  support : H345.R3.SupportLeaf draft
  orbits : H345.R3.OrbitsLeaf draft

variable {seed : OriginalRealization U} {labels : Diagram106Labels}

def AnchoredH3Input.cellular (I : AnchoredH3Input seed labels) :
    CellularExportR4 I.read.blueprint.core :=
  ⟨I.draft.cellular, initLeaf_of_h2_checks I.read.frame I.read.checked, I.support,
    fun i => pairCompatibility_of_support I.draft.cellular I.support i⟩

variable (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core)

/-- The selected H3a output over the literal middle named by the caller. -/
structure MiddleAtR5 where
  a : H3aCertificateR3 T
  provenance : G0middleR3 I.draft.flow.flow T a

def H3aTargetR5 : Prop := Nonempty (MiddleAtR5 I T)

def IdentOnR5 (m : MiddleAtR5 I T) : Prop :=
  ∀ i (v : Fin (I.read.blueprint.core.raw.Xhandles i).three → ℤ) (α : AIndex T i),
    (T.unverifiedCoefficients i).intersectionMap v α =
      I.draft.cellular.boundary i v (aIndexEquivR3 m.a i α)

theorem nonsingular_of_ident_on (m : MiddleAtR5 I T) (h : IdentOnR5 I T m) :
    AugmentedNonsingular T := fun i => by
  have he : ((T.unverifiedCoefficients i).intersectionMap :
        (Fin (I.read.blueprint.core.raw.Xhandles i).three → ℤ) → _) =
      (fun (w : ExchangedTwo I.read.blueprint.core i → ℤ) (α : AIndex T i) =>
        w (aIndexEquivR3 m.a i α)) ∘ I.draft.cellular.boundary i := funext fun v =>
    funext fun α => h i v α
  unfold Section10SkeletonR2.SignedIntersectionsR2.Nonsingular
  rw [he]
  exact (bijective_precomp (aIndexEquivR3 m.a i)).comp (excisionR4 I.cellular i)

structure PassAtR5 (m : MiddleAtR5 I T) where
  N : PassNormalization T
  C : PostPassConfiguration N
  c : HandlePassCertificateR2 (m.a.toR2 I.draft.flow.flow) N C
  provenance : G0pass (m.a.toR2 I.draft.flow.flow) N C c

/-- C is asked only on the selected middle after its selected IDENT check. -/
def H3cTargetR5 (m : MiddleAtR5 I T) (_ident : IdentOnR5 I T m) : Prop :=
  Nonempty (PassAtR5 I T m)

structure TowersAtR5 (m : MiddleAtR5 I T) (p : PassAtR5 I T m) where
  X : PostPassTowers p.N p.C
  J : RequestFamily p.N p.C X
  d : H3dCertificateR3 I.draft.flow.flow m.a X J

def H3dTargetR5 (m : MiddleAtR5 I T) (p : PassAtR5 I T m) : Prop :=
  Nonempty (TowersAtR5 I T m p)

structure PackageAtR5 where
  middle : MiddleAtR5 I T
  ident : IdentOnR5 I T middle
  pass : PassAtR5 I T middle
  towers : TowersAtR5 I T middle pass

def H3TargetOnR5 : Prop := Nonempty (PackageAtR5 I T)

def PackageAtR5.toR3 (p : PackageAtR5 I T) : PackageR3 I.read.blueprint I.draft.flow :=
  ⟨T, p.middle.a, nonsingular_of_ident_on I T p.middle p.ident, p.pass.N, p.pass.C,
    p.pass.c, p.towers.X, p.towers.J, p.towers.d, ⟨p.middle.provenance, p.pass.provenance⟩⟩

theorem PackageAtR5.toR3_middle (p : PackageAtR5 I T) : (p.toR3 I T).T = T := rfl

/-- The exact extra input read by the R3 master downstream of H3. -/
def CassonExtensionAtR5 (p : PackageAtR5 I T) : Prop :=
  H345.R2.CassonExtensionLeaf (p.toR3 I T)

def ActiveSuccessorB : Prop := ∃ i, 0 < (T.Bconstructed (i+1)).count

def ActiveH3TargetOnR5 : Prop := ActiveSuccessorB I T ∧ H3TargetOnR5 I T

theorem active_index_iff : ActiveSuccessorB I T ↔
    Nonempty (Σ i : ℕ, Fin (T.Bconstructed (i+1)).count) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨i, ⟨0, hi⟩⟩⟩
  · rintro ⟨⟨i, j⟩⟩
    exact ⟨i, Nat.zero_lt_of_lt j.isLt⟩

theorem h3Target_of_named_leaves (m : MiddleAtR5 I T)
    (h : IdentOnR5 I T m) (p : PassAtR5 I T m)
    (hd : H3dTargetR5 I T m p) : H3TargetOnR5 I T := by
  obtain ⟨d⟩ := hd
  exact ⟨⟨m, h, p, d⟩⟩

#print axioms nonsingular_of_ident_on
#print axioms PackageAtR5.toR3_middle
#print axioms h3Target_of_named_leaves
end Poincare4D.H3X
