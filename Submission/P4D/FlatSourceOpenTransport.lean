import Submission.P4D.Port436
import Submission.P4D.LashofHandleContract
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Spatial transport of regular families

The source changes used in Lashof's handle reduction (Aarhus 1970, pp.312–315)
must preserve regularity of the total parameter map. These operations prove
that property from actual open embeddings; continuity of individual slices
is not used as a replacement for total regularity.
-/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace LashofSourceTransport
open LashofHandleContract

variable {P M N Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace N] [TopologicalSpace Q]

/-- An actual spatial open embedding preserves the full regular-family condition. -/
def precomposeOpen (f : RegularFamily P M Q) (j : N → M)
    (hj : IsOpenEmbedding j) : RegularFamily P N Q where
  eval := f.eval.comp ⟨fun z => (z.1, j z.2),
    continuous_fst.prodMk (hj.continuous.comp continuous_snd)⟩
  regular := f.regular.comp
    ((Homeomorph.refl P).isOpenEmbedding.prodMap hj).isLocalHomeomorph

@[simp] theorem precomposeOpen_eval (f : RegularFamily P M Q) (j : N → M)
    (hj : IsOpenEmbedding j) (p : P) (x : N) :
    (precomposeOpen f j hj).eval (p,x) = f.eval (p,j x) := rfl

/-- A homeomorphism with a specified image containment gives a genuine open
embedding between the two open subspaces. No surjectivity onto `V` is needed. -/
def openMap (e : M ≃ₜ N) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens N) (h : MapsTo e U V) : U → V :=
  fun x => ⟨e x.val, h x.property⟩

theorem isOpenEmbedding_openMap (e : M ≃ₜ N) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens N) (h : MapsTo e U V) :
    IsOpenEmbedding (openMap e U V h) := by
  apply IsOpenEmbedding.of_comp _ V.isOpen.isOpenEmbedding_subtypeVal
  exact e.isOpenEmbedding.comp U.isOpen.isOpenEmbedding_subtypeVal

/-- Pull a regular family back along a homeomorphism on an actual open source. -/
def pullOpen (e : M ≃ₜ N) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens N) (h : MapsTo e U V)
    (f : RegularFamily P V Q) : RegularFamily P U Q :=
  precomposeOpen f (openMap e U V h) (isOpenEmbedding_openMap e U V h)

@[simp] theorem pullOpen_eval (e : M ≃ₜ N) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens N) (h : MapsTo e U V)
    (f : RegularFamily P V Q) (p : P) (x : U) :
    (pullOpen e U V h f).eval (p,x) = f.eval (p,⟨e x.val,h x.property⟩) := rfl

end LashofSourceTransport
