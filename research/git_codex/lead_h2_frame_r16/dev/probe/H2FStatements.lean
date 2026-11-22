import H2FMorseData

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H1.Handle.H1F (anchoredOriginalRealization)
open B2S
open H2.C2Algebra (colOpsMatrix)
open CompactTriadInterface (Handle)
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {O : AnchoredOutput seed} {w : Windows O} {L : Layout w}

/-- E1 selection. H2 PROOF_DAG:66,92; Freedman 3510–3521,3593–3599,3683–3686.
The initial raw tail is retained for the whole-pair interface. -/
def E1Selection (w : Windows O) : Prop :=
  StrictMono w.select ∧ w.select 0 = 0 ∧
  (∀ i, w.first i < w.middle i ∧ w.middle i < w.finish i ∧
    Odd (w.finish i - w.middle i)) ∧
  (∀ i, w.low i ≤ w.first i ∧ w.finish i ≤ w.high i) ∧
  ∀ c, ∃ N, ∀ i, N ≤ i → c ≤ w.low i

/-- A1. H2 PROOF_DAG:52; Freedman 3568–3570,3633–3640,3683–3686.
The three actual closed shells have precisely the physical-end/frontier corners. -/
def A1Target (w : Windows O) : Prop :=
  ∀ i,
    Nonempty (UnroundedShell (w.Y i)
      ((frontier (tail w (w.first i)) ∪ frontier (tail w (w.middle i))) ∩ cylinderBoundary U)) ∧
    Nonempty (UnroundedShell (w.Q i)
      ((frontier (tail w (w.middle i)) ∪ frontier (tail w (w.finish i))) ∩ cylinderBoundary U)) ∧
    Nonempty (UnroundedShell (w.whole i)
      ((frontier (tail w (w.first i)) ∪ frontier (tail w (w.finish i))) ∩ cylinderBoundary U))

/-- Which physical boundary supplies the base of this actual carved slab. -/
def SlabOn {K : BoundaryCollar U} {Z : RelTriad U} (s : CarvedSlab K Z)
    (E : Set (W U)) : Prop :=
  ∀ p ∈ s.base, K.map (p, ⟨0, by norm_num⟩) ∈ E

/-- A2. H2 PROOF_DAG:53,91; Freedman 3586–3592,3652–3654,3683–3693,3712–3715.
The fixed-collar slabs of 10.7 and 10.8 belong to the opened cores. -/
def A2Target (L : Layout w) (S : SlabLayout L) : Prop :=
  (∃ i, ((S.Yslabs i).away.carrier \ w.Y i).Nonempty) ∧
  ∀ i,
    (L.Yplus i).carrier = w.Y i ∪ (S.Yslabs i).carrier ∧
    (L.Qplus i).carrier = w.Q i ∪ (S.Qslabs i).carrier ∧
    (L.Z i).carrier = w.whole i ∪ ((S.Yslabs i).carrier ∪ (S.Qslabs i).carrier) ∧
    (S.Yslabs i).toward.carrier ⊆ w.Q i ∧
    SlabOn (S.Yslabs i).awayCarved (w.lowerEnd i) ∧
    SlabOn (S.Yslabs i).towardCarved (w.upperEnd i) ∧
    SlabOn (S.Qslabs i).awayCarved (w.upperEnd i) ∧
    SlabOn (S.Qslabs i).towardCarved (w.upperEnd i)

/-- A3. H2 PROOF_DAG:54,94; Freedman 3577–3584,3637–3640,3652–3654.
The rounded input includes the prescribed smooth boundary germs and side and
contains the frontier in its marked boundary. The final opening is in CoreData. -/
def A3Target (L : Layout w) (_Y : ∀ i, RoundedInput (L.Yplus i))
    (_Q : ∀ i, RoundedInput (L.Qplus i)) : Prop :=
  ∀ i, frontier (L.Yplus i).carrier ⊆ (L.Yplus i).boundary ∧
    frontier (L.Qplus i).carrier ⊆ (L.Qplus i).boundary

/-- B1. H2 PROOF_DAG:56; Freedman 3639–3662,3687–3690.
The inclusions are those of the same Y and its actual slab enlargement. -/
def B1Target (L : Layout w) (I : SlabInclusions L) : Prop :=
  ∀ i, (∀ y : w.Y i, Subsingleton (FundamentalGroup (w.Y i) y)) ∧
    Pi1Zero (w.Y i) (L.Yplus i).carrier (I.carrier i) ∧
    Pi1Zero (w.Ylower i) (L.Yplus i).lower (I.lower i) ∧
    Pi1Zero (w.Yupper i) (L.Yplus i).upper (I.upper i) ∧
    Pi1Data (L.Yplus i) ∧ Pi1Data (L.Qplus i)

/-- B2. H2 PROOF_DAG:57; Freedman 3663–3664,3712.
The exact ordered relative 2/3 output on the chosen A3 boundary germ.
The B2 lane's B2R2 supplies existence on this input with B1. -/
def B2Target {Z : RelTriad U} (A : RoundedInput Z) (S : MorseState A.boundaryData) : Prop :=
  Allowed S {2, 3} ∧ Ordered S

/-- B3a. H2 PROOF_DAG:58; Freedman 3663–3664,3712–3715.
A single actual cut away from the side uses the very same foot and cell. -/
def B3aTarget {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (M : MorsePresentation S) : Prop :=
  ∀ p : Crit S, Nonempty (AttachedCut (M.cut p))

/-- B3b. H2 PROOF_DAG:59,94; Freedman 3577–3584,3663–3664,3712–3715.
The final triad height is the transported original height and each native
step is the corresponding characteristic cell of this same filtration. -/
def B3bTarget {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (M : MorsePresentation S) : Prop :=
  (∀ x, S.f (M.core.opening.push (1,x)) = M.core.canonical.triad.regular.height x) ∧
  ∀ p : Crit S,
    ((Index S p = 2 → ∃ j,
      M.core.canonical.twoTrace j = range (M.cut p).cell ∧
      M.core.canonical.final (M.core.canonical.twoCenter j) = p.val) ∧
    (Index S p = 3 → ∃ j,
      M.core.canonical.threeTrace j = range (M.cut p).cell ∧
      M.core.canonical.final (M.core.canonical.threeCenter j) = p.val))

/-- C1. H2 PROOF_DAG:61; Freedman 3633–3636.
Finite integral basis of the actual relative tail module, with every class
lifted through inclusion of the real shell and its induced relative pair. -/
def C1Target (w : Windows O) (G : ∀ i, CarriedBasis w i) : Prop :=
  ∀ i k, ∃ c : integralRelativeHomology 3 (w.YLowerInTail i),
    integralRelativeHomologyMap 3 (w.YToTail i)
      (show MapsTo (w.YToTail i) (w.YLowerInTail i)
        (tailLower O.ends.raw (w.first i)) from fun _ hx => hx) c = (G i).basis k

/-- C2 geometry. H2 PROOF_DAG:62; Freedman 3663–3682.
On the same opened Y⁺, elementary operations act on labelled native
three-handles. B retains all twos and exactly the kernel prefix. -/
def C2Target {Y B : RelTriad U} {C : CanonicalPresentationR5 U}
    (K : SlidBody Y B C) : Prop :=
  K.stages 0 = C ∧ K.stages (Fin.last K.change.ops.length) = K.slid.canonical ∧
  (∀ j, (K.stages j).carrier = C.carrier ∧ (K.stages j).lower = C.lower ∧
    (K.stages j).upper = C.upper ∧ (K.stages j).side = C.side) ∧
  (∀ j : Fin K.change.ops.length,
    let M (s : Fin (K.change.ops.length + 1)) :
        Matrix (Fin C.triad.filtration.two) (Fin C.triad.filtration.three) ℤ :=
      fun a b => incidenceMatrix (K.stages s) ((K.stageTwo s).symm a) ((K.stageThree s).symm b)
    M j.succ = M j.castSucc * (K.change.ops.get j).toMatrix) ∧
  (∀ j k, incidenceMatrix K.slid.canonical j k =
    (incidenceMatrix C * colOpsMatrix K.change.ops) (K.slidTwo j) (K.slidThree k)) ∧
  B.carrier ⊆ Y.carrier ∧ B.lower = Y.lower ∧
  (∀ j, K.core.canonical.twoTrace j = K.slid.canonical.twoTrace (K.two j)) ∧
  (∀ k, K.core.canonical.threeTrace k = K.slid.canonical.threeTrace (K.retained k)) ∧
  (∀ j k, incidenceMatrix K.core.canonical j k =
    incidenceMatrix K.slid.canonical (K.two j) (K.retained k)) ∧
  Pi1Iso B.lower B.carrier B.lower_in ∧ Pi1Iso B.upper B.carrier B.upper_in

/-- D1. H2 PROOF_DAG:64; Freedman 3683–3718.
The closed carving uses the actual Z and B. The handle families exhibit
the relative reordering on the same cells, including all unused Y⁺ threes. -/
def D1Target (Z : RelTriad U) {Y B Q X : RelTriad U} {C : CanonicalPresentationR5 U}
    {K : SlidBody Y B C} {Qcore : CoreData Q} (V : ReorderedBody (X := X) K Qcore) : Prop :=
  B.carrier ⊆ Z.carrier ∧ X.carrier = closure (Z.carrier \ B.carrier) ∧
  (∀ j, range (fun q : Handle 2 => V.moveTwo j (0,q)) =
      Qcore.canonical.twoTrace (V.two j) ∧
    range (fun q : Handle 2 => V.moveTwo j (1,q)) = V.core.canonical.twoTrace j ∧
    ∀ t, IsClosedEmbedding (fun q : Handle 2 => V.moveTwo j (t,q))) ∧
  ∀ j,
    range (fun q : Handle 3 => V.moveThree j (0,q)) =
      Sum.elim Qcore.canonical.threeTrace (fun k => K.slid.canonical.threeTrace k.val) (V.three j) ∧
    range (fun q : Handle 3 => V.moveThree j (1,q)) = V.core.canonical.threeTrace j ∧
    ∀ t, IsClosedEmbedding (fun q : Handle 3 => V.moveThree j (t,q))

/-- D2. H2 PROOF_DAG:65; Freedman 3622,3716–3718.
Component-aware fundamental-group comparisons on the actual carved X. -/
def D2Target {Y B Q X : RelTriad U} {C : CanonicalPresentationR5 U}
    {K : SlidBody Y B C} {Qcore : CoreData Q} (_V : ReorderedBody (X := X) K Qcore) : Prop :=
  Pi1Iso X.lower X.carrier X.lower_in ∧ Pi1Iso X.upper X.carrier X.upper_in

/-- E1 provenance. H2 PROOF_DAG:66,92; Freedman 3593–3599.
Both final canonical carriers lie in the very same actual shell bracket. -/
def E1Between (w : Windows O) {B X : RelTriad U} (i : ℕ)
    (b : CoreData B) (x : CoreData X) : Prop :=
  b.canonical.carrier ⊆ tail w (w.low i) \ interior (tail w (w.high i)) ∧
  x.canonical.carrier ⊆ tail w (w.low i) \ interior (tail w (w.high i))

/-- A4. H2 PROOF_DAG:55; Freedman 3555–3557. The two actual smooth cores
have the frozen full smooth codimension-zero realization. -/
def A4Target {B X : RelTriad U} (b : CoreData B) (x : CoreData X) : Prop :=
  SmoothRealizationR5 b.canonical ∧ SmoothRealizationR5 x.canonical

/-- B4. H2 PROOF_DAG:60; Freedman 3663–3664,3680–3682,3712–3715.
Morse provenance on the final cores, after slides and reordering. -/
def B4Target {B X : RelTriad U} (b : CoreData B) (x : CoreData X) : Prop :=
  ChunkMorse b.canonical ∧ ChunkMorse x.canonical

/-- E2 geometry with the 10.6 labels still to be recovered.
H2 PROOF_DAG:67,91; Freedman 3623–3632,3720–3745.
S³ of the next chunk uses the closed difference of the indicated two
actual faces; the labelled arrows and slabs have genuine representatives. -/
def E2Incidence {S : SlabLayout L} (D : LegacySlabs S) : Prop :=
  (∃ i s, (D.slabs i s).carrier.Nonempty) ∧
  (∃ i f, (D.source f i).Nonempty) ∧
  ∀ i,
    let base := closure ((L.B (i + 1)).lower \ (L.Z i).upper)
    (D.slabs (i + 1) 2).lower = base ∨ (D.slabs (i + 1) 2).upper = base

/-- E2. H2 PROOF_DAG:67,91; Freedman 3623–3632,3720–3745.
The three actual seven-arrow data and the six carved slabs on the one collar. -/
def E2Target (S : SlabLayout L) : Prop :=
  ∃ D : LegacySlabs S, E2Incidence D

/-- C3 literal special case. H2 PROOF_DAG:63; Freedman 3620–3621,3680–3682.
The stronger literal case can be used where the core actually lies in the
tail. The general carved case uses the frozen enlarged pair instead. -/
def C3Literal (B : BlueprintR21 O) : Prop :=
  ∀ i, ∃ (g : C((B.Bexport i).canonical.spaces.X, O.ends.raw.tail (B.raw.tailIndex i)))
    (hg : MapsTo g (B.Bexport i).canonical.triad.faces.lower
      (tailLower O.ends.raw (B.raw.tailIndex i))),
    (∀ x, (g x).val = (B.Bexport i).canonical.final x) ∧
    ∀ k, ∃ c : LinearMap.ker
        (TriadContractR3.incidence (B.Bexport i).canonical.triad.homology),
      c.val = Pi.single ((B.Bexport i).d k) 1 ∧
      B.raw.homology_basis i k =
        integralRelativeHomologyMap 3 g hg ((B.Bexport i).canonical.triad.classes.map c)

/-- A2b local push-off. H2 PROOF_DAG:91; Freedman 3586–3592,3652–3654.
The actual neighbour is embedded throughout the push, with fixed values
off the chosen collar. At time one its interior overlap with the slab has
been cleared and the two regions give the same opened carrier. -/
def NeighbourPush (K : BoundaryCollar U) (old slabs opened : Set (W U)) : Prop :=
  ∃ push : C(unitInterval × old, W U),
    (∀ x : old, push (0,x) = x.val) ∧
    (∀ t, IsClosedEmbedding (fun x : old => push (t,x))) ∧
    (∀ t (x : old), x.val ∉ range K.map → push (t,x) = x.val) ∧
    (∀ t (x : old), push (t,x) ∈ opened) ∧
    range (fun x : old => push (1,x)) ∪ slabs = opened ∧
    Disjoint (range (fun x : old => push (1,x))) (interior slabs)

/-- A2b on the actual Y, Q and the one fixed collar. H2 PROOF_DAG:91;
Freedman 3586–3592,3652–3654,3683–3693. -/
def A2PushOff (L : Layout w) (S : SlabLayout L) : Prop :=
  ∀ i,
    NeighbourPush S.collar (w.Y i) (S.Yslabs i).carrier (L.Yplus i).carrier ∧
    NeighbourPush S.collar (w.Q i) (S.Qslabs i).carrier (L.Qplus i).carrier

end Poincare4D.H2F
