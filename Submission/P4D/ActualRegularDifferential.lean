import Submission.P4D.Port436
import Submission.P4D.LocalFormalRegularRealization
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.SubordinateMaxFunctions

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Lashof, printed p293: the actual differential of a regular parameter family.
The representative is defined near the entire diagonal section. Local total
regularity supplies fibre injectivity after a genuinely produced shrinking;
no global injectivity of any spatial slice is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily)
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace LashofActualDifferential

variable {E P M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q]

abbrev FamilyTangent (E P M : Type*) [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
    [ChartedSpace E M] :=
  PullbackTotal (tangentMicrobundle (E := E) (M := M))
    (ContinuousMap.snd : C(P × M,M))

/-- Keep both original physical points and the original parameter. -/
def pairedEvaluation (g : RegularFamily P M Q) : C(FamilyTangent E P M,Q × Q) :=
  ⟨fun z => (g.eval z.val.1,g.eval (z.val.1.1,z.val.2.2)),
    (g.eval.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (g.eval.continuous.comp
        ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))⟩

omit [ChartedSpace E Q] in
/-- A real open neighbourhood of the WHOLE section is selected from local
injectivity charts and a produced locally finite closed refinement. -/
private theorem exists_differential_source [T2Space (P × M)]
    [ParacompactSpace (P × M)] (g : RegularFamily P M Q) :
    ∃ S : Set (FamilyTangent E P M), IsOpen S ∧
      (∀ b : P × M,
        (pullback (tangentMicrobundle (E := E) (M := M))
          (ContinuousMap.snd : C(P × M,M))).sectionMap b ∈ S) ∧
      ∀ b : P × M, InjOn (pairedEvaluation (E := E) g)
        (S ∩ (fun z : FamilyTangent E P M => z.val.1) ⁻¹' {b}) := by
  classical
  have hlocal (b : P × M) :
      ∃ O : Set (P × M), IsOpen O ∧ b ∈ O ∧ InjOn g.total O := by
    obtain ⟨O,hO,hb,hi⟩ := g.regular.isLocallyInjective b
    exact ⟨O,hO,hb,hi⟩
  choose O hO hb hi using hlocal
  obtain ⟨_lam,C,hCc,hCf,hcov,hCO,_hOne,_hSupp,_hSub,_hNear⟩ :=
    MicrobundleHomotopy.exists_subordinate_max_functions O hO
      (iUnion_eq_univ_iff.mpr fun b => ⟨b,hb b⟩)
  let ξ := pullback (tangentMicrobundle (E := E) (M := M))
    (ContinuousMap.snd : C(P × M,M))
  let next : C(FamilyTangent E P M,P × M) :=
    ⟨fun z => (z.val.1.1,z.val.2.2),
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))⟩
  let V : (P × M) → Set (FamilyTangent E P M) := fun b => next ⁻¹' O b
  have hsV : ∀ i b, b ∈ C i → ξ.sectionMap b ∈ V i := by
    intro i b hbi
    exact hCO i hbi
  obtain ⟨S,hS,hs,hSV,_hW⟩ :=
    MicrobundleHomotopy.exists_common_section_neighborhood
      ξ.projection ξ.sectionMap ξ.projection.continuous ξ.projection_section
      C hCc hCf V (fun b => (hO b).preimage next.continuous) hsV
      (fun _ _ => univ) (fun _ _ => isOpen_univ) (fun _ _ _ _ _ => mem_univ _)
  refine ⟨S,hS,hs,?_⟩
  intro b x hx y hy he
  obtain ⟨i,hbi⟩ := iUnion_eq_univ_iff.mp hcov b
  have hxb : x.val.1 = b := hx.2
  have hyb : y.val.1 = b := hy.2
  have hxC : ξ.projection x ∈ C i := by
    change x.val.1 ∈ C i
    rw [hxb]
    exact hbi
  have hyC : ξ.projection y ∈ C i := by
    change y.val.1 ∈ C i
    rw [hyb]
    exact hbi
  have hxV : next x ∈ O i := hSV i x hx.1 hxC
  have hyV : next y ∈ O i := hSV i y hy.1 hyC
  have htotal : g.total (next x) = g.total (next y) := by
    change (x.val.1.1,g.eval (x.val.1.1,x.val.2.2)) =
      (y.val.1.1,g.eval (y.val.1.1,y.val.2.2))
    exact Prod.ext (congrArg (fun b : P × M => b.1) (hxb.trans hyb.symm))
      (congrArg (fun q : Q × Q => q.2) he)
  have hxy : next x = next y := hi i hxV hyV htotal
  apply Subtype.ext
  have hxprop : x.val.1.2 = x.val.2.1 := x.property
  have hyprop : y.val.1.2 = y.val.2.1 := y.property
  exact Prod.ext (hxb.trans hyb.symm)
    (Prod.ext (hxprop.symm.trans
      ((congrArg (fun b : P × M => b.2) (hxb.trans hyb.symm)).trans hyprop))
      (congrArg (fun b : P × M => b.2) hxy))

/-- The actual derivative representative of a total regular family.
The only extra base hypotheses are natural Hausdorff paracompactness, used
for the locally finite shrinking; neither slice injectivity nor a desired
formal representative is an input. -/
def differential [T2Space (P × M)] [ParacompactSpace (P × M)]
    (g : RegularFamily P M Q) :
    BundleMapRepresentative
      (pullback (tangentMicrobundle (E := E) (M := M))
        (ContinuousMap.snd : C(P × M,M)))
      (tangentMicrobundle (E := E) (M := Q)) g.eval := by
  let S := Classical.choose (exists_differential_source (E := E) g)
  have hS := Classical.choose_spec (exists_differential_source (E := E) g)
  exact { source := S
          open_source := hS.1
          section_mem_source := hS.2.1
          toFun := pairedEvaluation (E := E) g
          continuousOn_toFun := (pairedEvaluation (E := E) g).continuous.continuousOn
          map_section := fun _ => rfl
          projection_eq := fun _ _ => rfl
          fibre_injective := hS.2.2 }

/-- BOTH original point values, for every original tangent point; the formula
is not restricted to one chosen centre or a new base map. -/
@[simp] theorem differential_apply [T2Space (P × M)] [ParacompactSpace (P × M)]
    (g : RegularFamily P M Q) (z : FamilyTangent E P M) :
    (differential (E := E) g).toFun z =
      (g.eval z.val.1,g.eval (z.val.1.1,z.val.2.2)) := by
  rfl

/-- Actual agreement on one open spatial set gives literal differential
agreement wherever BOTH original physical points lie there. It does not
assert agreement of arbitrary formal data with the old family. -/
theorem differential_eq_on_paired_open
    [T2Space (P × M)] [ParacompactSpace (P × M)]
    (g h : RegularFamily P M Q) (O : TopologicalSpace.Opens M)
    (heq : ∀ p (x : O), g.eval (p,x.val) = h.eval (p,x.val))
    (z : FamilyTangent E P M) (hbase : z.val.1.2 ∈ O) (hfibre : z.val.2.2 ∈ O) :
    (differential (E := E) g).toFun z = (differential (E := E) h).toFun z := by
  simp only [differential_apply]
  exact Prod.ext (heq z.val.1.1 ⟨z.val.1.2,hbase⟩)
    (heq z.val.1.1 ⟨z.val.2.2,hfibre⟩)

/-- One ACTUAL open near-diagonal agreement neighbourhood over O is produced,
not a separate choice of germs for individual parameters. -/
theorem exists_common_differential_agreement
    [T2Space (P × M)] [ParacompactSpace (P × M)]
    (g h : RegularFamily P M Q) (O : TopologicalSpace.Opens M)
    (heq : ∀ p (x : O), g.eval (p,x.val) = h.eval (p,x.val)) :
    ∃ S : Set (FamilyTangent E P M), IsOpen S ∧
      (∀ b : P × M, b.2 ∈ O →
        (pullback (tangentMicrobundle (E := E) (M := M))
          (ContinuousMap.snd : C(P × M,M))).sectionMap b ∈ S) ∧
      S ⊆ (differential (E := E) g).source ∧
      S ⊆ (differential (E := E) h).source ∧
      ∀ z ∈ S, (differential (E := E) g).toFun z =
        (differential (E := E) h).toFun z := by
  let S : Set (FamilyTangent E P M) :=
    ((differential (E := E) g).source ∩ (differential (E := E) h).source) ∩
    {z | z.val.1.2 ∈ O} ∩ {z | z.val.2.2 ∈ O}
  have hc₁ : Continuous (fun z : FamilyTangent E P M => z.val.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
  have hc₂ : Continuous (fun z : FamilyTangent E P M => z.val.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  refine ⟨S,(((differential (E := E) g).open_source.inter
    (differential (E := E) h).open_source).inter
      (O.isOpen.preimage hc₁)).inter (O.isOpen.preimage hc₂),?_,?_,?_,?_⟩
  · intro b hb
    exact ⟨⟨⟨(differential (E := E) g).section_mem_source b,
      (differential (E := E) h).section_mem_source b⟩,hb⟩,hb⟩
  · exact fun _ hz => hz.1.1.1
  · exact fun _ hz => hz.1.1.2
  · exact fun z hz => differential_eq_on_paired_open g h O heq z hz.1.2 hz.2

end LashofActualDifferential

namespace LashofActualDifferential

variable {E P M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace P] [CompactSpace P]
  [TopologicalSpace M] [ChartedSpace E M]
  [T2Space (P × M)] [ParacompactSpace (P × M)]

/-- The canonical point-fibre realization applied to the DERIVED actual
representative recovers the SAME original g on one common spatial neighbourhood
for the entire compact parameter, with actual total regularity. This is the
point-germ d/s identity in Lashof p300, not relative handle realization of an
arbitrary supplied formal germ. -/
theorem exists_fixed_fibre_recovery (g : RegularFamily P M E) (p : M) :
    ∃ (U : TopologicalSpace.Opens M) (_hp : p ∈ U)
      (G : RegularFamily P U E),
      IsOpenEmbedding (fun z : P × U => (z.1,G.eval z)) ∧
      (∀ a, IsOpenEmbedding (fun x : U => G.eval (a,x))) ∧
      (∀ a (x : U), G.eval (a,x) = g.eval (a,x.val)) := by
  obtain ⟨U,hp,G,htotal,hslice,_hcenter,hvalue⟩ :=
    LocalFormalRegularRealization.exists_uniform_local_regular_family p g.eval
      (differential (E := E) g)
  refine ⟨U,hp,G,htotal,hslice,?_⟩
  intro a x
  have hv := (hvalue a x).2
  rw [differential_apply] at hv
  exact (congrArg Prod.snd hv).symm

end LashofActualDifferential
