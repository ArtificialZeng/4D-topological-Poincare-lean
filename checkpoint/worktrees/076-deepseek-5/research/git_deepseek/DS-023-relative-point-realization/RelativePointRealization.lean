import ActualPointGermInverse

/-! DS-023: relative fixed-point realization on an entire parameter subspace.

Lashof, printed p.300: the actual point-germ inverse is produced on ONE spatial
neighbourhood, uniformly in the whole compact parameter.  The present file
consumes that theorem relatively: a prescribed parameter subspace `S` carries an
old actual regular family `g`, and the original representative `F` agrees with
`g` on one common spatial open set `O` over all of `S`.  The produced family `G`
then agrees with `g` on one (possibly smaller) common spatial open set `V`,
retaining the fixed-point derivative inverse and both original source
membership laws for the SAME `G`.

This is the relative point-germ consumer of Lashof p.300, not full B, S2 or the
original Poincare theorem. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofHandleContract (RegularFamily)

namespace DSRelativePointRealization

variable {E A M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [MetricSpace M] [ChartedSpace E M]

/-- Relative point-germ realization on an entire prescribed parameter subspace.

Input `g` is an actual total-regular family over `S × M`, and `O` is one common
spatial open neighbourhood on which the original formal representative `F`
evaluates to exactly the old family pair `(g(s,p),g(s,y))`.  The conclusion is
one actual total-regular family `G` over `A × U` (with its total open embedding
and all slice open embeddings), the same fixed-point values as `f`, and ONE
common open `V ⊆ U ∩ O` carrying both original source memberships, the literal
derivative-inverse identity against `F`, and the old-family equality over all of
`S`.  No whole-`A` old family and no desired `G` are assumed. -/
theorem exists_relative_point_realization (p : M) (f : C(A × M,E))
    (F : BundleMapRepresentative
      (pullback (tangentMicrobundle (E := E) (M := M))
        (ContinuousMap.snd : C(A × M,M)))
      (tangentMicrobundle (E := E) (M := E)) f)
    (S : Set A) (g : RegularFamily S M E)
    (O : TopologicalSpace.Opens M) (hpO : p ∈ O)
    (hcompat : ∀ (s : S) (y : O),
      tangentFibrePoint (E := E) p s.val y.val ∈ F.source ∧
      F.toFun (tangentFibrePoint (E := E) p s.val y.val) =
        (g.eval (s,p), g.eval (s,y.val))) :
    ∃ (U : TopologicalSpace.Opens M) (hp : p ∈ U) (G : RegularFamily A U E),
      IsOpenEmbedding (fun z : A × U => (z.1,G.eval z)) ∧
      (∀ a, IsOpenEmbedding (fun x : U => G.eval (a,x))) ∧
      (∀ a, G.eval (a,⟨p,hp⟩) = f (a,p)) ∧
      ∃ (V : TopologicalSpace.Opens M) (_hpV : p ∈ V)
        (hVU : V ≤ U) (hVO : V ≤ O),
        ∀ (s : S) (y : V),
          tangentFibrePoint (E := E) p s.val y.val ∈ F.source ∧
          tangentFibrePoint (E := E) (P := U) ⟨p,hp⟩ s.val
            ⟨y.val,hVU y.property⟩ ∈
              (LashofActualDifferential.differential (E := E) G).source ∧
          (LashofActualDifferential.differential (E := E) G).toFun
            (tangentFibrePoint (E := E) (P := U) ⟨p,hp⟩ s.val
              ⟨y.val,hVU y.property⟩) =
            F.toFun (tangentFibrePoint (E := E) p s.val y.val) ∧
          G.eval (s.val,⟨y.val,hVU y.property⟩) = g.eval (s,y.val) := by
  obtain ⟨U,hp,G,htotal,hslice,hcenter,V₀,hpV₀,hV₀U,hderiv⟩ :=
    LashofActualPointGerm.exists_fixed_point_derivative_inverse (E := E) p f F
  let V : TopologicalSpace.Opens M := V₀ ⊓ O
  have hpV : p ∈ V := ⟨hpV₀,hpO⟩
  have hVU : V ≤ U := fun _y hy => hV₀U hy.1
  have hVO : V ≤ O := fun _y hy => hy.2
  refine ⟨U,hp,G,htotal,hslice,hcenter,V,hpV,hVU,hVO,?_⟩
  intro s y
  have h1 := hderiv s.val ⟨y.val,y.property.1⟩
  have hD := h1.2.2
  rw [LashofActualDifferential.differential_apply] at hD
  have h2 := hcompat s ⟨y.val,hVO y.property⟩
  have hsub : (⟨y.val,hVU y.property⟩ : U) = ⟨y.val,hV₀U y.property.1⟩ :=
    Subtype.ext rfl
  refine ⟨h1.1,?_,?_,?_⟩
  · simpa [hsub] using h1.2.1
  · simpa [hsub] using hD
  · have hpair :
        (G.eval (s.val,⟨p,hp⟩), G.eval (s.val,⟨y.val,hVU y.property⟩)) =
          (g.eval (s,p), g.eval (s,y.val)) := hD.trans h2.2
    exact congrArg Prod.snd hpair

end DSRelativePointRealization
