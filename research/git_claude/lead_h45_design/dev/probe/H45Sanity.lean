import H45Assembly
import H3SanityR3

/-!
# §10 H4 and H5 — compiled checks (LEAD-CL-H45-DESIGN)

Original theorem INCOMPLETE. No whole instance of `BlueprintR21` is constructed here; the checks are
conditional statements over an arbitrary H3 revision-3 package.
* TRIVIAL HONEST INSTANCE: `h4_trivial` (no towers: the H4 output exists), `trivialBSide`,
  `trivialXSide`, `h5_trivial` (no towers, trivial Casson isotopies, the `δ` pattern
  already present: the identity motions are a Whitney action, for ANY H4 output).
* FALSE VARIANTS rejected: `twoTricksOnePair_rejected` (two tricks on one Whitney pair),
  `legacy_support_rejected` (the unedited port's `K⁺`-tubes-only support, as soon as one
  intersection point is on no flow line from the level of the copies).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H45.Sanity
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Poincare4D.H3
open Poincare4D.H3.Sanity (idIsotopy idIsotopy_image)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

section Trivial
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B}

/-- TRIVIAL INSTANCE, H4: a package without towers has an H4 output. -/
theorem h4_trivial (Pk : PackageR3 B F) (hB : ∀ m, (Pk.T.Bconstructed m).count = 0)
    (hX : ∀ i, (Pk.X.XT i).count = 0) : H4TargetAt Pk :=
  ⟨{ H := ⟨fun i j => (Fin.cast (hB i) j).elim0, fun i j => (Fin.cast (hX i) j).elim0⟩
     Hm := ⟨fun i j => (Fin.cast (hB (i+1)) j).elim0⟩
     Bproduced := fun i j => (Fin.cast (hB i) j).elim0
     Xproduced := fun i j => (Fin.cast (hX i) j).elim0
     Mproduced := fun i j => (Fin.cast (hB (i+1)) j).elim0
     Bcovered := fun i j => (Fin.cast (hB i) j).elim0
     Xcovered := fun i j => (Fin.cast (hX i) j).elim0
     Mcovered := fun i j => (Fin.cast (hB (i+1)) j).elim0
     Bcollar := fun i j => (Fin.cast (hB i) j).elim0
     Mcollar := fun i j => (Fin.cast (hB (i+1)) j).elim0
     Xshadow := fun i j => (Fin.cast (hX i) j).elim0 }⟩

/-- TRIVIAL INSTANCE, H5 B side: no B towers, trivial Casson isotopies, identity
motions; for ANY H4 output. -/
def trivialBSide (Pk : PackageR3 B F) (Ho : H4Output Pk)
    (hB : ∀ m, (Pk.T.Bconstructed m).count = 0)
    (hc : ∀ m t x, (Pk.a.bsys m).casson.map t x = x) : BSide Pk Ho where
  Bmove := fun _ => idIsotopy U
  whitney := fun _ => idIsotopy U
  half_casson := fun m t x => (hc m t x).symm
  half_whitney := fun m _ x => (hc m 1 x).symm
  formula0 := fun j => (Fin.cast (hB 0) j).elim0
  formula := fun i j => (Fin.cast (hB (i+1)) j).elim0
  start0 := fun j => (Fin.cast (hB 0) j).elim0
  start := fun i j => (Fin.cast (hB (i+1)) j).elim0
  action0 := fun j => (Fin.cast (hB 0) j).elim0
  action := fun i j => (Fin.cast (hB (i+1)) j).elim0
  support := ⟨empty_subset _, fun _ => empty_subset _⟩
  level := fun _ t => idIsotopy_image t _
  boundary := fun _ _ _ _ => rfl
  offB := by
    intro m k j
    rw [idIsotopy_image, Set.disjoint_left]
    rintro p ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨s', rfl⟩, hEq⟩
    have e : (Pk.a.bsys m).d k s = (Pk.a.bsys m).a j s' :=
      Subtype.ext (by rw [(Pk.a.bsys m).d_eq, (Pk.a.bsys m).a_eq, hc]; exact hEq.symm)
    exact (Fin.cast (hB m) ((Pk.a.bsys m).cover.coverage.symm ⟨k, j, ⟨s, s', e⟩⟩).1).elim0
  plus_transport := fun m => (Pk.prov.1.2.2.2.1 m).some.plus

theorem movedD_id (Pk : PackageR3 B F) (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three) :
    movedD Pk (fun _ => idIsotopy U) i k = Subtype.val '' range (Pk.N.descending i k) :=
  idIsotopy_image _ _

theorem movedA_id (Pk : PackageR3 B F) (i : ℕ) (a : AIndex Pk.T i) :
    movedA Pk (fun _ => idIsotopy U) i a = (Pk.T.withPostPass Pk.X).Xascending i a := by
  cases a with
  | inl a => rfl
  | inr a => cases a <;> exact idIsotopy_image _ _

/-- TRIVIAL INSTANCE, H5 X side: no X towers, identity motions, given that the passed
spheres already meet the augmented ascending collection in the `δ` pattern. -/
def trivialXSide (Pk : PackageR3 B F) (Ho : H4Output Pk) (hX : ∀ i, (Pk.X.XT i).count = 0)
    (hδ : ∀ i k a,
      (Pk.N.matching i k = a → ∃ p, Subtype.val '' range (Pk.N.descending i k) ∩
          (Pk.T.withPostPass Pk.X).Xascending i a = {p} ∧
        Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.T.M2 i)
          ((Pk.T.withPostPass Pk.X).Xascending i a)
          (Subtype.val '' range (Pk.N.descending i k)) p)) ∧
      (Pk.N.matching i k ≠ a → Disjoint (Subtype.val '' range (Pk.N.descending i k))
        ((Pk.T.withPostPass Pk.X).Xascending i a))) :
    XSide Pk Ho (fun _ => idIsotopy U) where
  Xmove := fun _ => idIsotopy U
  formula := fun i j => (Fin.cast (hX i) j).elim0
  start := fun i j => (Fin.cast (hX i) j).elim0
  action := fun i j => (Fin.cast (hX i) j).elim0
  support := fun _ => empty_subset _
  boundary := fun _ _ _ _ => rfl
  level := fun _ t => idIsotopy_image t _
  local_supports := fun _ => ⟨univ, Filter.univ_mem, by simp [idIsotopy]⟩
  delta := fun i k a => by
    rw [movedD_id, movedA_id]
    exact hδ i k a

/-- TRIVIAL INSTANCE, H5: COMPILED. -/
theorem h5_trivial (Pk : PackageR3 B F) (Ho : H4Output Pk)
    (hB : ∀ m, (Pk.T.Bconstructed m).count = 0) (hX : ∀ i, (Pk.X.XT i).count = 0)
    (hc : ∀ m t x, (Pk.a.bsys m).casson.map t x = x)
    (hδ : ∀ i k a,
      (Pk.N.matching i k = a → ∃ p, Subtype.val '' range (Pk.N.descending i k) ∩
          (Pk.T.withPostPass Pk.X).Xascending i a = {p} ∧
        Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.T.M2 i)
          ((Pk.T.withPostPass Pk.X).Xascending i a)
          (Subtype.val '' range (Pk.N.descending i k)) p)) ∧
      (Pk.N.matching i k ≠ a → Disjoint (Subtype.val '' range (Pk.N.descending i k))
        ((Pk.T.withPostPass Pk.X).Xascending i a))) :
    H5TargetAt Pk Ho :=
  ⟨⟨trivialBSide Pk Ho hB hc, trivialXSide Pk Ho hX hδ⟩⟩

/-- The trivial instance also satisfies H3's support bound: it is a one-move action. -/
theorem h5_trivial_oneMove (Pk : PackageR3 B F) (Ho : H4Output Pk)
    (hB : ∀ m, (Pk.T.Bconstructed m).count = 0)
    (hc : ∀ m t x, (Pk.a.bsys m).casson.map t x = x) :
    Nonempty (OneMoveActionR3 F.flow Pk.d Ho.H Ho.Hm) :=
  ⟨(trivialBSide Pk Ho hB hc).toOneMove ⟨empty_subset _, fun _ => empty_subset _⟩⟩

end Trivial

section FalseVariants

/-- FALSE VARIANT: two Whitney tricks on ONE pair, the second after the first (one for
the handle returned on the `K⁺` track, one for the `K⁻` track). -/
structure TwoTricksOnePair (D A : Set (W U)) (p q : W U) where
  first : W U → W U
  second : W U → W U
  t1 : RemovesPair first D A p q
  t2 : RemovesPair second (first '' D) A p q

/-- REJECTED, COMPILED: after the first trick the pair is gone. -/
theorem twoTricksOnePair_rejected (D A : Set (W U)) (p q : W U) :
    IsEmpty (TwoTricksOnePair D A p q) :=
  ⟨fun v => two_tricks_rejected v.t1 v.t2⟩

variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddleR3 Bc} {N : PassNormalizationR3 T}
  {J : RequestFamilyR3 T} {H : ReturnedFamilyR3 J} {M : PrescribedMotionR3 H}

/-- FALSE VARIANT rejected, COMPILED: the unedited port action (support of the B motion
in the `K⁺` tubes only) does not exist when a raw descending sphere of `B_i` meets an
ascending sphere in a point that is on no flow line from the level of the copies. -/
theorem legacy_support_rejected (i : ℕ) (k : Fin (Bc.raw.Bhandles i).three)
    (j : Fin (Bc.raw.Bhandles i).two) (p : W U)
    (hd : p ∈ T.Bdescending i k) (ha : p ∈ T.Bascending i j)
    (hno : ∀ jj, ¬ OnTrackFrom (J.Brequest i jj).flow (T.BthreadLevel i) p) :
    IsEmpty (WhitneyActionR3 N H M) :=
  ⟨fun I => (legacy_point_on_track I i k j p hd ha).elim fun jj h => hno jj h⟩

end FalseVariants
end Poincare4D.H45.Sanity
