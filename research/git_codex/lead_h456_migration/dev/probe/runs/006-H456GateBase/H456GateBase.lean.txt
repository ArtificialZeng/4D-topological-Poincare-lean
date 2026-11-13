import H456H4H5
import RevH3R4OwnerGate
import RevH3R4Consumers
import RevH3R4Initial
import H45Assembly
import H3AssemblyR4
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3.OwnerH45CheckR4
open Poincare4D.H2R5 (BlueprintR21)
open Poincare4D.H45
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B} {Pk : PackageR3 B F} {Ho : H4Output Pk}
variable (I : H5Output Pk Ho)
  (hs : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target)
  (hb : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth i 7) →
    (I.b.Bmove i).map t x = x)
  (hl : ∀ i t, (I.b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7)
example (D : RemainingGeometryR3 R)
    (hw : D.whitney_formula O.ends B.core (Pk.T.withPostPass Pk.X) Pk.J.toLegacy Ho.H I.motion) :
    H5TargetR3 R D (Pk.N.toLegacy Pk.X) Ho.H := I.portH5 hs hb hl D hw
example (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three) :
    H2R5PortH6.movedDescending (I.toPort hs hb hl) i k = movedD Pk I.x.Xmove i k :=
  toPort_movedDescending I hs hb hl i k
example (i : ℕ) (α : AIndex Pk.T i) :
    H2R5PortH6.movedAscending (I.toPort hs hb hl) i α = movedA Pk I.b.Bmove i α :=
  toPort_movedAscending I hs hb hl i α
example (i : ℕ) : (I.toPort hs hb hl).removed i = I.removed i := toPort_removed I hs hb hl i
example (i : ℕ) : (I.toPort hs hb hl).added i = I.added i := toPort_added I hs hb hl i
example (L : FinalBeltDataR4 F.flow Pk.a I.b.Bmove I.b.whitney)
    (hp : FinalPairingR4 Pk.X I.b.Bmove I.b.whitney I.x.Xmove L)
    (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three) (α : AIndex Pk.T i)
    (hm : Pk.N.matching i k = α) :
    ∃ p, H2R5PortH6.movedDescending (I.toPort hs hb hl) i k ∩ range (L.belt i α) = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.T.M2 i) (range (L.belt i α))
        (H2R5PortH6.movedDescending (I.toPort hs hb hl) i k) p) := by
  obtain ⟨p, he, _⟩ := (I.x.delta i k α).1 hm
  rw [toPort_movedDescending]
  refine ⟨p, ?_⟩
  rcases α with α | (α | α) <;>
    exact final_deltaR4 I.b.Bmove I.b.whitney I.x.Xmove L hp i k _ p hm he
end Poincare4D.H3.OwnerH45CheckR4

/-! Live RR4-5 checks below use the revised declarations. The complete author
R3 regression above is byte-for-byte unchanged. Geometry stays conditional. -/
namespace Poincare4D.H456.Gate
open Poincare4D.H2R5 (BlueprintR21)
open Poincare4D.H3 Poincare4D.H45
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} {Pk : PackageR4 B Q} {Ho : H4OutputR4 Pk}
variable (I : H5OutputR4 Pk.toR3 Ho)
  (hs : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target)
  (hb : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.toR3.T.Nsmooth i 7) →
    (I.b.Bmove i).map t x = x)
  (hl : ∀ i t, (I.b.Bmove i).map t '' (Pk.toR3.T.N i 7) = Pk.toR3.T.N i 7)

include hs hb hl in
theorem live_portH5 (D : RemainingGeometryR3 R)
    (hw : D.whitney_formula O.ends B.core (Pk.toR3.T.withPostPass Pk.toR3.X)
      Pk.toR3.J.toLegacy Ho.H I.motion) :
    H5TargetR3 R D (Pk.toR3.N.toLegacy Pk.toR3.X) Ho.H :=
  I.portH5R4 hs hb hl D hw

theorem live_final_delta (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three)
    (α : AIndex Pk.toR3.T i) (hm : Pk.toR3.N.matching i k = α) :
    ∃ p, movedD Pk.toR3 I.x.Xmove i k ∩ range (I.belts.belt i α) = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.toR3.T.M2 i)
        (range (I.belts.belt i α)) (movedD Pk.toR3 I.x.Xmove i k) p) :=
  (I.final_delta i k α).1 hm

theorem live_belt_embedding (i : ℕ) (α : AIndex Pk.toR3.T i) :
    Topology.IsEmbedding (I.belts.belt i α) := I.belt_embedding i α

theorem live_belt_level (i : ℕ) (α : AIndex Pk.toR3.T i) :
    range (I.belts.belt i α) ⊆ Pk.toR3.T.M2 i := I.belt_level i α

/-- The original normalization is read from this same R4 joint export. -/
theorem live_initial_complex : (I.toPortComplex hs hb hl).removed 0 = ∅ :=
  H3.RevH3R4Initial.port_removed_empty Q.cellular (I.toPortComplex hs hb hl)

end Poincare4D.H456.Gate
