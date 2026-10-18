import LocalFormalRegularRealization

/-! Actual original puncture seed consumed locally; no global immersion is
assumed or obtained. The same subtype topology and native induced atlas are used. -/
noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace LocalFormalRegularRealization

variable {A M : Type*} [TopologicalSpace A] [CompactSpace A]
  [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

/-- The original h supplies the formal representative on the whole parameter
product. Its fixed fibre at q is realized by an actual TOTAL-regular family
on an actual common neighborhood. No formal or actual family is an input. -/
theorem exists_actual_puncture_local_regular
    (h : M ≃ₕ Sphere4) (p : M) (q : ({p}ᶜ : Set M))
    (f : C(A × ({p}ᶜ : Set M),Euclidean4)) :
    ∃ (F : BundleMapRepresentative
        (pullback (actualPunctureTangent p) ContinuousMap.snd)
        (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)) f)
      (U : TopologicalSpace.Opens ({p}ᶜ : Set M)) (hq : q ∈ U)
      (G : LashofHandleContract.RegularFamily A U Euclidean4),
      IsOpenEmbedding (fun z : A × U => (z.1,G.eval z)) ∧
      (∀ a, IsOpenEmbedding (fun x : U => G.eval (a,x))) ∧
      (∀ a, G.eval (a,⟨q,hq⟩) = f (a,q)) ∧
      ∀ (a : A) (x : U),
        (⟨((a,q),(q,x.val)),rfl⟩ : PullbackTotal (actualPunctureTangent p)
          (ContinuousMap.snd : C(A × ({p}ᶜ : Set M),({p}ᶜ : Set M)))) ∈ F.source ∧
        F.toFun ⟨((a,q),(q,x.val)),rfl⟩ = (f (a,q),G.eval (a,x)) := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
  have ht : (pullback (actualPunctureTangent p)
      (ContinuousMap.snd : C(A × ({p}ᶜ : Set M),({p}ᶜ : Set M)))).IsTrivial :=
    (actualPunctureTangent_isTrivial h p).pullback ContinuousMap.snd
  obtain ⟨F⟩ := nonempty_modelTangentRepresentative_of_isTrivial _ ht f
  obtain ⟨U,hq,G,htotal,hslice,hcenter,hvalue⟩ :=
    exists_uniform_local_regular_family q f F
  exact ⟨F,U,hq,G,htotal,hslice,hcenter,hvalue⟩

end LocalFormalRegularRealization
