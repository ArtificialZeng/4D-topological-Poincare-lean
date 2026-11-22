import R11FCanonicalR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O} {Q : JointExportR4 B}

/-- The original honest sphere, read directly in the ambient carrier. -/
def honestBeltOfPackage (_Pk : PackageR4 B Q) (i : ℕ)
    (j : Fin (B.core.raw.Xhandles i).two) : C(Sphere2,W U) :=
  ⟨fun s => (((B.core.raw.Xhandles i).ascending j) s).val,
    continuous_subtype_val.comp ((B.core.raw.Xhandles i).ascending j).continuous⟩

theorem honestBeltOfPackage_embedding (Pk : PackageR4 B Q) (i : ℕ)
    (j : Fin (B.core.raw.Xhandles i).two) : IsEmbedding (honestBeltOfPackage Pk i j) :=
  IsEmbedding.subtypeVal.comp ((B.core.raw.Xhandles i).ascending_emb j).isEmbedding

theorem honestBeltOfPackage_level (Pk : PackageR4 B Q) (i : ℕ)
    (j : Fin (B.core.raw.Xhandles i).two) :
    range (honestBeltOfPackage Pk i j) ⊆ Pk.toR3.T.M2 i := by
  rintro _ ⟨s,rfl⟩
  exact Pk.toR3.T.M1inM2 i
    ((Pk.toR3.T.Xsystem i).middle_in ((B.core.raw.Xhandles i).ascending j s).property)

theorem honestBeltOfPackage_range (Pk : PackageR4 B Q) (i : ℕ)
    (j : Fin (B.core.raw.Xhandles i).two) :
    range (honestBeltOfPackage Pk i j) =
      Subtype.val '' (Pk.toR3.T.Xsystem i).ascendingCarrier (Sum.inl j) := by
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨(Pk.toR3.T.Xsystem i).ascending (Sum.inl j) s,mem_range_self s,rfl⟩
  · rintro ⟨y,⟨s,rfl⟩,rfl⟩
    exact mem_range_self s

variable {seed : OriginalRealization U} {C : CanonicalReturns seed}

theorem canonical_honest_pairing (b : CanonicalBAction C) (x : CanonicalXSide C b)
    (i : ℕ) (k : (canonicalR3World C).Row i) (j : (canonicalR3World C).H i) :
    let G := canonicalR3World C
    let a : G.Column i := Sum.inl j
    let D := G.movedD x i k
    let A := G.movedA b i a
    D ∩ range (honestBeltOfPackage C.h3 i j) = D ∩ A ∧
      (G.matching i k = a → ∀ p, D ∩ A = {p} →
        G.transverse i (range (honestBeltOfPackage C.h3 i j)) D p) := by
  dsimp only
  have hr : range (honestBeltOfPackage C.h3 i j) =
      (canonicalR3World C).movedA b i (Sum.inl j) := honestBeltOfPackage_range C.h3 i j
  rw [hr]
  refine ⟨rfl,fun hm p hp => ?_⟩
  obtain ⟨q,hq,ht⟩ := (x.delta i k (Sum.inl j)).1 hm
  have he : ({q} : Set (W U)) = {p} := hq.symm.trans hp
  have hqp : q = p := Set.singleton_injective he
  exact hqp ▸ ht

end Poincare4D.R11F.R3
