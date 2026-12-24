import Submission.P4D.Port436
import Submission.P4D.LashofHandleContract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace ParametricManifoldEmbedding

variable {B E M N : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N]

private theorem isOpen_image_in_charts
    (g : B × M → B × N) (hg : Continuous g)
    (hfst : ∀ z, (g z).1 = z.1) (hi : Injective g)
    (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N E)
    {S : Set (B × M)} (hS : IsOpen S)
    (hSc : ∀ z ∈ S, z.2 ∈ c.source)
    (hSd : ∀ z ∈ S, (g z).2 ∈ d.source) : IsOpen (g '' S) := by
  let C := (OpenPartialHomeomorph.refl B).prod c
  let D := (OpenPartialHomeomorph.refl B).prod d
  let V : Set (B × E) := C.target ∩ C.symm ⁻¹' S
  let k : B × E → B × E := fun z => D (g (C.symm z))
  have hV : IsOpen V := C.isOpen_inter_preimage_symm hS
  have hcV (z : B × E) (hz : z ∈ V) : C.symm z ∈ C.source := C.map_target hz.1
  have hdV (z : B × E) (hz : z ∈ V) : g (C.symm z) ∈ D.source :=
    ⟨mem_univ _,hSd _ hz.2⟩
  have hk : ContinuousOn k V := D.continuousOn.comp
    (hg.continuousOn.comp (C.continuousOn_symm.mono inter_subset_left)
      (fun _ _ => mem_univ _)) hdV
  have hbase (z : B × E) : (k z).1 = z.1 := by
    exact hfst (C.symm z)
  have hkinj : InjOn k V := by
    intro z hz w hw he
    apply C.symm.injOn hz.1 hw.1
    exact hi (D.injOn (hdV z hz) (hdV w hw) he)
  have hopen : IsOpen (k '' V) :=
    PunctureSmoothing.Microbundle.isOpen_image_of_fiberwise_injective hV hk
      (fun z _ => hbase z) (by
        intro b x hx y hy he
        exact congrArg Prod.snd (hkinj hx hy
          (Prod.ext ((hbase (b,x)).trans (hbase (b,y)).symm) he)))
  have himage : g '' S = D.source ∩ D ⁻¹' (k '' V) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hxc : x ∈ C.source := ⟨mem_univ _,hSc x hx⟩
      refine ⟨⟨mem_univ _,hSd x hx⟩,C x,⟨C.map_source hxc,?_⟩,?_⟩
      · change C.symm (C x) ∈ S
        simpa only [C.left_inv hxc] using hx
      · change D (g (C.symm (C x))) = D (g x)
        rw [C.left_inv hxc]
    · rintro ⟨hz,q,hq,he⟩
      exact ⟨C.symm q,hq.2,D.injOn (hdV q hq) hz he⟩
  rw [himage]
  exact D.isOpen_inter_preimage hopen

/-- Parametric invariance of domain on arbitrary equal-model manifolds.
The parameter is an arbitrary topological space. -/
theorem isOpenEmbedding_of_fiberwise_injective
    [ChartedSpace E M] [ChartedSpace E N]
    (g : B × M → B × N) (hg : Continuous g)
    (hfst : ∀ z, (g z).1 = z.1)
    (hinj : ∀ b, Injective (fun x => (g (b,x)).2)) : IsOpenEmbedding g := by
  have hi : Injective g := by
    rintro ⟨b,x⟩ ⟨b',y⟩ he
    have hb : b = b' := (hfst (b,x)).symm.trans
      ((congrArg Prod.fst he).trans (hfst (b',y)))
    subst b'
    exact Prod.ext rfl (hinj b (congrArg Prod.snd he))
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hg hi
  intro S hS
  let piece (z : B × M) : Set (B × M) :=
    (S ∩ Prod.snd ⁻¹' (chartAt E z.2).source) ∩
      g ⁻¹' (Prod.snd ⁻¹' (chartAt E (g z).2).source)
  have hpiece (z : B × M) : IsOpen (piece z) :=
    (hS.inter ((chartAt E z.2).open_source.preimage continuous_snd)).inter
      (((chartAt E (g z).2).open_source.preimage continuous_snd).preimage hg)
  have hcover : S = ⋃ z, piece z := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨z,⟨hz,mem_chart_source E z.2⟩,
        mem_chart_source E (g z).2⟩
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact hi.1.1
  rw [hcover,image_iUnion]
  apply isOpen_iUnion
  intro z
  exact isOpen_image_in_charts g hg hfst hi
    (chartAt E z.2) (chartAt E (g z).2) (hpiece z)
    (fun _ hx => hx.1.2) (fun _ hx => hx.2)

/-- Joint continuity and injectivity of each manifold slice produce an open
embedding of the actual parameter-space product. -/
theorem isOpenEmbedding_total [ChartedSpace E M] [ChartedSpace E N]
    (f : C(B × M,N)) (hi : ∀ b, Injective (fun x => f (b,x))) :
    IsOpenEmbedding (fun z : B × M => (z.1,f z)) :=
  isOpenEmbedding_of_fiberwise_injective (E := E)
    (fun z => (z.1,f z)) (continuous_fst.prodMk f.continuous) (fun _ => rfl) hi

/-- Actual total-regular family with the original evaluation, without an
assumed total regularity or jointly continuous inverse. -/
def regularFamily [ChartedSpace E M] [ChartedSpace E N]
    (f : C(B × M,N)) (hi : ∀ b, Injective (fun x => f (b,x))) :
    LashofHandleContract.RegularFamily B M N where
  eval := f
  regular := (isOpenEmbedding_total (E := E) f hi).isLocalHomeomorph

/-- The precise bridge from a simultaneous continuous slice-embedding push
to the TOTAL-regular source family consumed by original-front recovery. -/
theorem regular_omission_of_slice_embeddings [ChartedSpace E M]
    (Ψ : C(unitInterval × M,M)) (hzero : ∀ x, Ψ (0,x) = x)
    (hemb : ∀ t, IsOpenEmbedding (fun x => Ψ (t,x)))
    (D : Set M) (hmiss : Disjoint (range (fun x => Ψ (1,x))) D) :
    ∃ ψ : LashofHandleContract.RegularFamily unitInterval M M,
      ψ.eval = Ψ ∧ (∀ x, ψ.eval (0,x) = x) ∧
      (∀ t, IsOpenEmbedding (fun x => ψ.eval (t,x))) ∧
      Disjoint (range (fun x => ψ.eval (1,x))) D := by
  exact ⟨regularFamily (E := E) Ψ (fun t => (hemb t).injective),
    rfl,hzero,hemb,hmiss⟩

/-- The total regularity producer applies to a nonempty actual manifold and
retains the original, parameter-dependent translation formula. -/
theorem real_translation_example :
    ∃ f : LashofHandleContract.RegularFamily ℝ ℝ ℝ,
      ∀ p x, f.eval (p,x) = p+x := by
  let g : C(ℝ × ℝ,ℝ) := ⟨fun z => z.1+z.2,continuous_fst.add continuous_snd⟩
  exact ⟨regularFamily (E := ℝ) g (fun _ _ _ h => add_left_cancel h),fun _ _ => rfl⟩

end ParametricManifoldEmbedding
