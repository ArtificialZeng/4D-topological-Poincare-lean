import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.ActualLocalImmersion
import Submission.P4D.ParametricManifoldEmbedding

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual canonical fixed-fibre local realization is TOTAL-regular,
with exactly the same map, original representative source and values. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace LocalFormalRegularRealization

variable {E A P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [CompactSpace A]
  [TopologicalSpace P] [ChartedSpace E P]

/-- No total-regularity premise is supplied: actual slice embeddings and the
original joint map produce total openness on the induced open submanifold. -/
theorem exists_uniform_local_regular_family (p : P) (f : C(A × P,E))
    (F : BundleMapRepresentative
      (pullback (tangentMicrobundle (E := E) (M := P)) ContinuousMap.snd)
      (tangentMicrobundle (E := E) (M := E)) f) :
    ∃ (U : TopologicalSpace.Opens P) (hp : p ∈ U)
      (G : LashofHandleContract.RegularFamily A U E),
      IsOpenEmbedding (fun z : A × U => (z.1,G.eval z)) ∧
      (∀ a, IsOpenEmbedding (fun x : U => G.eval (a,x))) ∧
      (∀ a, G.eval (a,⟨p,hp⟩) = f (a,p)) ∧
      ∀ (a : A) (x : U), tangentFibrePoint (E := E) p a x.val ∈ F.source ∧
        F.toFun (tangentFibrePoint (E := E) p a x.val) = (f (a,p),G.eval (a,x)) := by
  obtain ⟨U,hU,hp,g,hg,hcenter,hvalue⟩ := exists_uniform_local_immersion p f F
  let V : TopologicalSpace.Opens P := ⟨U,hU⟩
  let G := ParametricManifoldEmbedding.regularFamily (E := E)
    (M := V) g (fun a => (hg a).injective)
  exact ⟨V,hp,G,ParametricManifoldEmbedding.isOpenEmbedding_total (E := E) (M := V) g
    (fun a => (hg a).injective),hg,hcenter,hvalue⟩

/-- The original formal pullback germ supplies its actual representative,
with the SAME chart source and chart values, not a desired local immersion. -/
theorem exists_uniform_local_regular_of_formal_germ (p : P) (f : C(A × P,E))
    (e : GermEquiv
      (pullback (tangentMicrobundle (E := E) (M := P)) ContinuousMap.snd)
      (pullback (tangentMicrobundle (E := E) (M := E)) f)) :
    ∃ (U : TopologicalSpace.Opens P) (hp : p ∈ U)
      (G : LashofHandleContract.RegularFamily A U E),
      IsOpenEmbedding (fun z : A × U => (z.1,G.eval z)) ∧
      (∀ a, IsOpenEmbedding (fun x : U => G.eval (a,x))) ∧
      (∀ a, G.eval (a,⟨p,hp⟩) = f (a,p)) ∧
      ∀ (a : A) (x : U), tangentFibrePoint (E := E) p a x.val ∈ e.chart.source ∧
        (e.chart (tangentFibrePoint (E := E) p a x.val)).val.2 =
          (f (a,p),G.eval (a,x)) := by
  exact exists_uniform_local_regular_family p f e.fromPullbackRepresentative

end LocalFormalRegularRealization
