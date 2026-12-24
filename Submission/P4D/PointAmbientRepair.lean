import Submission.P4D.Port436
import Submission.P4D.UniformPointEmbedding
import Submission.P4D.CubeExtension
import Submission.P4D.NeighborhoodLiftTransport
import Submission.P4D.ParameterBaseChange

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A compact parameter cube gives a genuine common embedded neighborhood of
an original point. The proved Theorem C extends that family in the Euclidean
target; its normalization is initially only at the zero vertex. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap
open LashofHandleContract

namespace LashofPointAmbientRepair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [LocallyCompactSpace E]

theorem exists_ambient_realization (h4 : Module.finrank ℝ E = 4)
    (k : ℕ) (U : TopologicalSpace.Opens E)
    (g : RegularFamily (Cube k × unitInterval) U E) (x₀ : E) (hx₀ : x₀ ∈ U) :
    ∃ (W : TopologicalSpace.Opens E), x₀ ∈ W ∧ ∃ hWU : W ≤ U,
      ∃ K : ((Cube k × unitInterval) × E) ≃ₜ ((Cube k × unitInterval) × E),
        (∀ z, (K z).1 = z.1) ∧
        ∀ p (x : W), (K (p,g.eval ((0,0),⟨x.val,hWU x.property⟩))).2 =
          g.eval (p,⟨x.val,hWU x.property⟩) := by
  obtain ⟨W,hxW,hWU,hi⟩ :=
    LashofUniformPointEmbedding.exists_uniform_point_embedding U g x₀ hx₀
  let j : W → U := fun x => ⟨x.val,hWU x.property⟩
  have hj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_comp _ U.isOpenEmbedding'
    exact W.isOpenEmbedding'
  let g₀ : W → E := fun x => g.eval ((0,0),j x)
  have hslice : IsLocalHomeomorph (fun x : U => g.eval ((0,0),x)) := by
    let r : C(PUnit.{1}, Cube k × unitInterval) := ⟨fun _ => (0,0), continuous_const⟩
    have hpull := LashofRegularTimePasting.localHomeomorph_parameterPullback g.regular r
    exact (Homeomorph.uniqueProd PUnit.{1} E).isLocalHomeomorph.comp
      (hpull.comp (Homeomorph.uniqueProd PUnit.{1} U).symm.isLocalHomeomorph)
  have hg₀ : IsOpenEmbedding g₀ :=
    (hslice.comp hj.isLocalHomeomorph).isOpenEmbedding_of_injective (hi (0,0))
  let V : TopologicalSpace.Opens E := ⟨range g₀,hg₀.isOpen_range⟩
  let e : W ≃ₜ V := hg₀.isEmbedding.toHomeomorph
  let h : C((Cube k × unitInterval) × V,E) :=
    ⟨fun z => g.eval (z.1,j (e.symm z.2)),
      g.eval.continuous.comp
        (continuous_fst.prodMk (hj.continuous.comp (e.symm.continuous.comp continuous_snd)))⟩
  have hhi : ∀ p, Injective (fun x : V => h (p,x)) := by
    intro p x y he
    exact e.symm.injective (hi p he)
  have hz (x : V) : h ((0,0),x) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply x)
  have hc : ({g₀ ⟨x₀,hxW⟩} : Set E) ⊆ V := by
    intro y hy
    exact mem_singleton_iff.mp hy ▸ mem_range_self _
  have H : LashofCubeExtension.ExtensionProperty E (Cube k × unitInterval) (0,0) := by
    simpa only [LashofCubeAdapter.cubeProductHomeomorph_symm_zero] using
      (LashofCubeExtension.cubical_extension h4 (k+1)).transport
        (LashofCubeAdapter.cubeProductHomeomorph k).symm
  obtain ⟨S,_hS,R,hR,hRi,_hRzero,_hRfix,N,hcN,hNV,heq⟩ :=
    H ⊤ V le_top h hhi (fun _ _ => mem_univ _) hz {g₀ ⟨x₀,hxW⟩}
      (isCompact_singleton) hc
  let J := Homeomorph.Set.univ E
  let B : Cube k × unitInterval → E ≃ₜ E := fun p => (J.symm.trans (R p)).trans J
  have hB : Continuous (fun z : (Cube k × unitInterval) × E => B z.1 z.2) :=
    J.continuous.comp (hR.comp (continuous_fst.prodMk (J.symm.continuous.comp continuous_snd)))
  have hBi : Continuous (fun z : (Cube k × unitInterval) × E => (B z.1).symm z.2) :=
    J.continuous.comp (hRi.comp (continuous_fst.prodMk (J.symm.continuous.comp continuous_snd)))
  let K : ((Cube k × unitInterval) × E) ≃ₜ ((Cube k × unitInterval) × E) :=
    { toFun := fun z => (z.1,B z.1 z.2)
      invFun := fun z => (z.1,(B z.1).symm z.2)
      left_inv := fun z => Prod.ext rfl ((B z.1).symm_apply_apply z.2)
      right_inv := fun z => Prod.ext rfl ((B z.1).apply_symm_apply z.2)
      continuous_toFun := continuous_fst.prodMk hB
      continuous_invFun := continuous_fst.prodMk hBi }
  let W' : TopologicalSpace.Opens E :=
    ⟨Subtype.val '' (g₀ ⁻¹' (N : Set E)),
      W.isOpenEmbedding'.isOpenMap _ (N.isOpen.preimage hg₀.continuous)⟩
  have hxW' : x₀ ∈ W' := ⟨⟨x₀,hxW⟩,hcN (mem_singleton _),rfl⟩
  have hW'W : W' ≤ W := by rintro y ⟨x,hx,rfl⟩; exact x.property
  refine ⟨W',hxW',fun _ hx => hWU (hW'W hx),K,fun _ => rfl,?_⟩
  intro p x
  obtain ⟨y,hy,hyx⟩ := x.property
  have he := heq p ⟨g₀ y,hy⟩
  have hey : e.symm ⟨g₀ y,hNV hy⟩ = y := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  change (R p ⟨g₀ y,mem_univ _⟩).val = g.eval (p,j (e.symm ⟨g₀ y,hNV hy⟩)) at he
  rw [hey] at he
  change (R p ⟨g.eval ((0,0),_),mem_univ _⟩).val = g.eval (p,_)
  have hxj : (⟨x.val, hWU (hW'W x.property)⟩ : U) = j y := Subtype.ext hyx.symm
  simpa only [g₀, hxj] using he

end LashofPointAmbientRepair

#print axioms LashofPointAmbientRepair.exists_ambient_realization
