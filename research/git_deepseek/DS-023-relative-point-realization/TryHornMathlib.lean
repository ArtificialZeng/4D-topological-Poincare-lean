import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Topology

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofHandleContract (RegularFamily)
open Convexity

namespace DSRelativePointRealization

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace M] [ChartedSpace E M]

/-- The literal horn predicate of the canonical `HornSpatial.horn`, written on
the native `StdSimplex` model with all parameters retained. -/
def horn {m : ℕ} (i : Fin (m+2)) : Set (StdSimplex ℝ (Fin (m+2))) :=
  {p | ∃ j, j ≠ i ∧ p.weights j = 0}

section Horn

local instance t2SpaceStdSimplex (m : ℕ) :
    T2Space (StdSimplex ℝ (Fin (m+2))) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m+2))).t2Space

example {m : ℕ} (i : Fin (m+2)) (p : M) (f : C(StdSimplex ℝ (Fin (m+2)) × M,E))
    (F : BundleMapRepresentative
      (pullback (tangentMicrobundle (E := E) (M := M))
        (ContinuousMap.snd : C(StdSimplex ℝ (Fin (m+2)) × M,M)))
      (tangentMicrobundle (E := E) (M := E)) f)
    (g : RegularFamily (horn i) M E)
    (O : TopologicalSpace.Opens M) (hpO : p ∈ O)
    (hcompat : ∀ (s : horn i) (y : O),
      tangentFibrePoint (E := E) p s.val y.val ∈ F.source ∧
      F.toFun (tangentFibrePoint (E := E) p s.val y.val) =
        (g.eval (s,p), g.eval (s,y.val))) :
    ∃ (U : TopologicalSpace.Opens M) (hp : p ∈ U)
      (G : RegularFamily (StdSimplex ℝ (Fin (m+2))) U E),
      IsOpenEmbedding (fun z : StdSimplex ℝ (Fin (m+2)) × U => (z.1,G.eval z)) ∧
      (∀ a, IsOpenEmbedding (fun x : U => G.eval (a,x))) ∧
      (∀ a, G.eval (a,⟨p,hp⟩) = f (a,p)) ∧
      ∃ (V : TopologicalSpace.Opens M) (_hpV : p ∈ V)
        (hVU : V ≤ U) (hVO : V ≤ O),
        ∀ (s : horn i) (y : V),
          tangentFibrePoint (E := E) p s.val y.val ∈ F.source ∧
          tangentFibrePoint (E := E) (P := U) ⟨p,hp⟩ s.val
            ⟨y.val,hVU y.property⟩ ∈
              (LashofActualDifferential.differential (E := E) G).source ∧
          (LashofActualDifferential.differential (E := E) G).toFun
            (tangentFibrePoint (E := E) (P := U) ⟨p,hp⟩ s.val
              ⟨y.val,hVU y.property⟩) =
            F.toFun (tangentFibrePoint (E := E) p s.val y.val) ∧
          G.eval (s.val,⟨y.val,hVU y.property⟩) = g.eval (s,y.val) := by
  exact exists_relative_point_realization p f F (horn i) g O hpO hcompat

end Horn

end DSRelativePointRealization
