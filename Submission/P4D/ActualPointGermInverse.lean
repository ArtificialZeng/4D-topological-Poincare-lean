import Submission.P4D.Port436
import Submission.P4D.ActualRegularDifferential
import Mathlib.Topology.EMetricSpace.Paracompact

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Lashof, printed p300: the fixed-point formal germ is recovered by the
actual derivative of its produced local regular family. The original formal
base is preserved ONLY at the fixed point; no moving-base equality is claimed. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofHandleContract (RegularFamily)

namespace LashofActualPointGerm

variable {E A M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [MetricSpace M] [ChartedSpace E M]

/-- An arbitrary original formal representative gives an actual local family
whose actual selected derivative agrees with it on ONE common fixed-point
fibre neighbourhood. Both different source types and both source memberships
are retained literally. No desired derivative equality is input. -/
theorem exists_fixed_point_derivative_inverse (p : M) (f : C(A × M,E))
    (F : BundleMapRepresentative
      (pullback (tangentMicrobundle (E := E) (M := M))
        (ContinuousMap.snd : C(A × M,M)))
      (tangentMicrobundle (E := E) (M := E)) f) :
    ∃ (U : TopologicalSpace.Opens M) (hp : p ∈ U)
      (G : RegularFamily A U E),
      IsOpenEmbedding (fun z : A × U => (z.1,G.eval z)) ∧
      (∀ a, IsOpenEmbedding (fun x : U => G.eval (a,x))) ∧
      (∀ a, G.eval (a,⟨p,hp⟩) = f (a,p)) ∧
      ∃ (V : TopologicalSpace.Opens M) (_hpV : p ∈ V) (hVU : V ≤ U),
      ∀ (a : A) (y : V),
        tangentFibrePoint (E := E) p a y.val ∈ F.source ∧
        tangentFibrePoint (E := E) (P := U) ⟨p,hp⟩ a
          ⟨y.val,hVU y.property⟩ ∈
            (LashofActualDifferential.differential (E := E) G).source ∧
        (LashofActualDifferential.differential (E := E) G).toFun
          (tangentFibrePoint (E := E) (P := U) ⟨p,hp⟩ a
            ⟨y.val,hVU y.property⟩) =
          F.toFun (tangentFibrePoint (E := E) p a y.val) := by
  obtain ⟨U,hp,G,htotal,hslices,hcenter,hvalue⟩ :=
    LocalFormalRegularRealization.exists_uniform_local_regular_family p f F
  let pU : U := ⟨p,hp⟩
  let D := LashofActualDifferential.differential (E := E) G
  let J : C(A × U,LashofActualDifferential.FamilyTangent E A U) :=
    ⟨fun z => tangentFibrePoint (E := E) pU z.1 z.2,
      ((continuous_fst.prodMk continuous_const).prodMk
        (continuous_const.prodMk continuous_snd)).subtype_mk _⟩
  have hO : IsOpen (J ⁻¹' D.source) := D.open_source.preimage J.continuous
  have hsection : (univ : Set A) ×ˢ ({pU} : Set U) ⊆ J ⁻¹' D.source := by
    rintro ⟨a,y⟩ ⟨_,hy⟩
    have hy' : y = pU := hy
    subst y
    exact D.section_mem_source (a,pU)
  obtain ⟨B,W,_hB,hW,hAB,hpW,hBW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO hsection
  let V : TopologicalSpace.Opens M :=
    ⟨Subtype.val '' W,U.isOpen.isOpenMap_subtype_val W hW⟩
  have hpV : p ∈ V := ⟨pU,hpW (mem_singleton _),rfl⟩
  have hVU : V ≤ U := by
    rintro y ⟨z,_hz,rfl⟩
    exact z.property
  have hmem (a : A) (y : V) :
      tangentFibrePoint (E := E) (P := U) pU a
        ⟨y.val,hVU y.property⟩ ∈ D.source := by
    obtain ⟨z,hz,hzy⟩ := y.property
    have hz' : (⟨y.val,hVU y.property⟩ : U) = z := Subtype.ext hzy.symm
    rw [hz']
    exact hBW (show (a,z) ∈ B ×ˢ W from ⟨hAB (mem_univ a),hz⟩)
  refine ⟨U,hp,G,htotal,hslices,hcenter,V,hpV,hVU,?_⟩
  intro a y
  refine ⟨(hvalue a ⟨y.val,hVU y.property⟩).1,hmem a y,?_⟩
  rw [LashofActualDifferential.differential_apply]
  change (G.eval (a,pU),G.eval (a,⟨y.val,hVU y.property⟩)) = _
  rw [hcenter a]
  exact (hvalue a ⟨y.val,hVU y.property⟩).2.symm

end LashofActualPointGerm
