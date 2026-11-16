# Continuation 3: frozen remaining input DisjointPaths U

This is a proposition definition, NOT an asserted axiom or a proved fact.
The exact compiled source is source/H1I2R3DisjointPaths.lean, pinned by
STATEMENT_FREEZE.sha256 after its successful probe and official build.

For every old X, every neat frontier N, every open ambient support B, every
finite index type, every assignment of physical sides and every already chosen
finite continuous path family lying in B on those sides with endpoints in X,
the input asks for finitely many exterior ArcRequests with disjoint closed path
images inside B. It must reproduce EACH given endpoint connection inside the
new network's corresponding physical side.

This is relative general position WITH finite frontier cutting. It includes
no branch selection, spanning forest existence, Inv1, OriginalRealization,
uniform depth, pi0 injectivity, NetworkLeaf, or NetInjectiveRouting assertion.
No smooth HandleSite is constructed. The independent ArcSiteLeaf task is untouched.

```lean
def DisjointPaths (U : Opens P) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)), IsOpen B →
    ∀ (ι : Type) [Finite ι] (s : ι → Side) (p q : ι → W U) (γ : ∀ i, Path (p i) (q i)),
      (∀ i, p i ∈ X ∧ q i ∈ X) →
      (∀ i t, γ i t ∈ B ∩ sideSet U (s i)) →
      ∃ (j : ℕ) (A : Fin j → ArcRequest X),
        Pairwise (fun i k => Disjoint (range (A i).path) (range (A k).path)) ∧
        (∀ i, range (A i).path ⊆ B) ∧
        ∀ i, JoinedIn (networkGraph X A ∩ sideSet U (s i)) (p i) (q i)
```

Theorems in H1I2R3Routing prove, without other open input:
- netInjectiveRouting_of_disjointPaths R : DisjointPaths U -> NetInjectiveRouting R
- networkLeaf_holds' R : DisjointPaths U -> NetworkLeaf R
- i2GeometryW_of_arc_disjointPaths R : ArcSiteLeaf U -> DisjointPaths U -> i2GeometryW R

Uniform d=1 is proved from R.control; b depends on the finite path family via
its compact image union and actual exhaustion, as permitted by the frozen target.
