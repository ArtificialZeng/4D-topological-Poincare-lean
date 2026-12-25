import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A1_LocalCapReplace4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Changes of coordinates supported in the framed interior of a cap.
Disjoint local coordinate changes on one immersed cap can be performed together. -/

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private theorem preservesSupport {X : Type*} {S : Set X} {f : X → X}
    (hinj : Injective f) (hfix : ∀ x ∉ S, f x = x) : MapsTo f S S := by
  intro x hx
  by_contra ho
  exact ho ((hinj (hfix _ ho)).symm ▸ hx)

/-- Disjoint supported diffeomorphisms combine on their original source
sets even if several selected crossings belong to the same immersed cap. -/
theorem cdxAstraV3B_finite_source_coordinate_changes {I : Type*} [Finite I]
    (U : I → Set Euc4) (hdis : Pairwise (Disjoint on U))
    (f : I → SmoothEucDiffeo 4) (hfix : ∀ i z, z ∉ U i → (f i).toEquiv z = z) :
    ∃ F : SmoothEucDiffeo 4,
      (∀ i z, z ∈ U i → F.toEquiv z = (f i).toEquiv z) ∧
      ∀ z, (∀ i, z ∉ U i) → F.toEquiv z = z := by
  classical
  let _ := Fintype.ofFinite I
  have aux (s : Finset I) : ∃ F : SmoothEucDiffeo 4,
      (∀ i ∈ s, ∀ z ∈ U i, F.toEquiv z = (f i).toEquiv z) ∧
      ∀ z, (∀ i ∈ s, z ∉ U i) → F.toEquiv z = z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨SmoothEucDiffeo.refl _,by simp,fun _ _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨F,hF,hout⟩ := ih
      refine ⟨F.trans (f i),?_,?_⟩
      · intro j hj z hz
        change (f i).toEquiv (F.toEquiv z) = _
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · rw [hout z (fun k hk => disjoint_left.mp
            (hdis (show j ≠ k by rintro rfl; exact hi hk)) hz)]
        · rw [hF j hj' z hz]
          exact hfix i _ (disjoint_left.mp (hdis (show j ≠ i by rintro rfl; exact hi hj'))
            (preservesSupport (f j).toEquiv.injective (hfix j) hz))
      · intro z hz
        change (f i).toEquiv (F.toEquiv z) = z
        rw [hout z (fun j hj => hz j (Finset.mem_insert_of_mem hj)), hfix i z (hz _ (Finset.mem_insert_self _ _))]
  obtain ⟨F,hF,hO⟩ := aux Finset.univ
  exact ⟨F,fun i => hF i (Finset.mem_univ i),fun z hz => hO z fun i _ => hz i⟩

/-- A change of all four source coordinates inside the framed interior
preserves the cap's attaching map, full image and open framed image. -/
theorem cdxAstraV3B_reparametrize_cap_interior
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (F : SmoothEucDiffeo 4) {U : Set Euc4} (hU : U ⊆ handleToEuc4 '' handleInterior)
    (hfix : ∀ z ∉ U, F.toEquiv z = z) :
    ∃ D : SmoothCap4D b,
      D.disc.extMap = C.disc.extMap ∘ F.toEquiv ∧
      range D.disc.framing = range C.disc.framing ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  classical
  let openBase := {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  have perm (S : Set Euc4) (hs : U ⊆ S) : F.toEquiv '' S = S := by
    have mem (x) : F.toEquiv x ∈ S ↔ x ∈ S := by
      by_cases h : x ∈ U
      · exact iff_of_true (hs (preservesSupport F.toEquiv.injective hfix h)) (hs h)
      · rw [hfix x h]
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩
      exact (mem x).mpr h
    · intro h
      exact ⟨F.toEquiv.symm y,(mem _).mp (by simpa using h),F.toEquiv.apply_symm_apply y⟩
  have hr : F.toEquiv '' range handleToEuc4 = range handleToEuc4 :=
    perm _ (hU.trans (image_subset_range ..))
  have ho : F.toEquiv '' (handleToEuc4 '' openBase) = handleToEuc4 '' openBase :=
    perm _ (hU.trans (image_mono (by exact fun _ hp => hp.1)))
  let E := C.disc.extMap ∘ F.toEquiv
  have hcd : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E :=
    C.disc.contMDiff_extMap.comp F.contDiff_toFun.contMDiff
  have ext_eq : C.disc.extMap ∘ handleToEuc4 = C.disc.framing := funext C.disc.extMap_eq
  have hrE : range (E ∘ handleToEuc4) = range C.disc.framing := by
    change range (C.disc.extMap ∘ F.toEquiv ∘ handleToEuc4) = _
    rw [Set.range_comp, Set.range_comp, hr, ← Set.range_comp, ext_eq]
  have hoE : (E ∘ handleToEuc4) '' openBase = C.disc.framing '' openBase := by
    change (C.disc.extMap ∘ F.toEquiv ∘ handleToEuc4) '' openBase = _
    rw [Set.image_comp,Set.image_comp,ho,← Set.image_comp,ext_eq]
  have hbij (p : StandardHandle) : Bijective
      (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p)) := by
    obtain ⟨q,hq⟩ := hr.subset (mem_image_of_mem _ (mem_range_self p))
    have hd := (contMDiffAt_iff.mp (C.disc.contMDiff_extMap (handleToEuc4 q))).2
    have hd' : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 q)) ∘ C.disc.extMap)
        (handleToEuc4 q) := by
      simpa [modelWithCornersSelf_coe, Function.comp_def] using
        (hd.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    change Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (F.toEquiv (handleToEuc4 p))) ∘ C.disc.extMap)
      ∘ F.toEquiv) (handleToEuc4 p))
    rw [← hq, fderiv_comp _ (hq ▸ hd') (F.contDiff_toFun.differentiable (by simp) _), ← hq]
    exact (C.bij_fderiv q).comp (F.bijective_fderiv _)
  let D : SmoothCap4D b := {
    disc := {
      framing := ⟨E ∘ handleToEuc4,hcd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      extMap := E
      contMDiff_extMap := hcd
      extMap_eq := fun _ => rfl
      agrees_boundary := fun p => by
        have hout : handleToEuc4 p.1 ∉ U := by
          intro h
          obtain ⟨q,hq,he⟩ := hU h
          have eq := isEmbedding_handleToEuc4.injective he
          rw [eq] at hq
          exact (mem_ball_zero_iff.mp hq.1).ne (mem_sphere_zero_iff_norm.mp p.2)
        exact (congrArg C.disc.extMap (hfix _ hout)).trans
          ((C.disc.extMap_eq _).trans (C.disc.agrees_boundary _))
      disjoint_K := hrE.symm ▸ C.disc.disjoint_K
      locally_injective := fun p => by
        obtain ⟨V,hV,hInj⟩ := swFPatch_locally_inj_of_bijective_fderiv isOpen_univ
          (Set.mem_univ _) hcd.contMDiffOn (hbij p)
        exact ⟨_,isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hV,
          fun _ hx _ hy he => isEmbedding_handleToEuc4.injective (hInj hx hy he)⟩ }
    bij_fderiv := hbij
    open_disj_bdy := hoE.symm ▸ C.open_disj_bdy }
  exact ⟨D,rfl,hrE,hoE⟩

#print axioms cdxAstraV3B_finite_source_coordinate_changes
#print axioms cdxAstraV3B_reparametrize_cap_interior
end Poincare4DModern.Core
