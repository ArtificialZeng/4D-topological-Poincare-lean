import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionReverse
import Submission.P4D.DifferentialGeometry.Topology.InvarianceOfDomainManifold

noncomputable section

/-! The fixed tangent fibre of a genuine formal representative is realized
on an actual common neighbourhood, uniformly over compact parameters.
This is the point-germ step in Lees' disc argument, not a global realization
of the original formal base map. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle
open Set Topology Function
open scoped ContinuousMap

variable {E A P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [TopologicalSpace P]
  [ChartedSpace E P]

/-- The actual source point in the tangent fibre over the fixed point p,
with its original compact-family parameter retained. -/
def tangentFibrePoint (p : P) (a : A) (x : P) :
    PullbackTotal (tangentMicrobundle (E:=E) (M:=P))
      (ContinuousMap.snd : C(A×P,P)) :=
  ⟨((a,p),(p,x)),rfl⟩

/-- Evaluating the original representative on one fixed tangent fibre gives
actual local immersions on a common open neighbourhood for all compact
parameters. The new family is jointly continuous, all actual source points
remain in the original representative domain, and its full values are kept.
No local immersion or source neighbourhood is supplied as an input. -/
theorem exists_uniform_local_immersion [CompactSpace A] (p : P)
    (f : C(A×P,E))
    (F : BundleMapRepresentative
      (pullback (tangentMicrobundle (E:=E) (M:=P)) ContinuousMap.snd)
      (tangentMicrobundle (E:=E) (M:=E)) f) :
    ∃ (U : Set P) (_hU : IsOpen U) (hp : p∈U) (g : C(A×U,E)),
      (∀ a, IsOpenEmbedding (fun x : U ↦ g (a,x))) ∧
      (∀ a, g (a,⟨p,hp⟩) = f (a,p)) ∧
      ∀ (a : A) (x : U), tangentFibrePoint (E:=E) p a x.val ∈ F.source ∧
        F.toFun (tangentFibrePoint (E:=E) p a x.val) = (f (a,p),g (a,x)) := by
  let I : C(A×P,PullbackTotal (tangentMicrobundle (E:=E) (M:=P))
      (ContinuousMap.snd : C(A×P,P))) :=
    ⟨fun z ↦ tangentFibrePoint (E:=E) p z.1 z.2,
      ((continuous_fst.prodMk continuous_const).prodMk
        (continuous_const.prodMk continuous_snd)).subtype_mk _⟩
  have hO : IsOpen (I ⁻¹' F.source) := F.open_source.preimage I.continuous
  have hsection : (univ : Set A) ×ˢ ({p} : Set P) ⊆ I ⁻¹' F.source := by
    rintro ⟨a,x⟩ ⟨_,hx⟩
    have hx' : x=p := hx
    subst x
    exact F.section_mem_source (a,p)
  obtain ⟨V,U,_,hU,hV,hpU,hVU⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hO hsection
  have hp : p∈U := hpU (mem_singleton p)
  have hmem (a : A) (x : P) (hx : x∈U) : I (a,x)∈F.source :=
    hVU ⟨hV (mem_univ a),hx⟩
  let j : C(A×U,PullbackTotal (tangentMicrobundle (E:=E) (M:=P))
      (ContinuousMap.snd : C(A×P,P))) :=
    I.comp ⟨fun z ↦ (z.1,z.2.val),
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  have hj (z : A×U) : j z∈F.source := hmem z.1 z.2.val z.2.property
  let g : C(A×U,E) :=
    ⟨fun z ↦ (F.toFun (j z)).2,
      continuous_snd.comp
        (F.continuousOn_toFun.domRestrict.comp (j.continuous.subtype_mk hj))⟩
  have hproj (a : A) (x : U) :
      (F.toFun (I (a,x.val))).1 = f (a,p) := F.projection_eq _ (hmem a x.val x.property)
  have hvalue (a : A) (x : U) :
      F.toFun (I (a,x.val)) = (f (a,p),g (a,x)) :=
    Prod.ext (hproj a x) rfl
  have hginj (a : A) : Injective (fun x : U ↦ g (a,x)) := by
    intro x y hxy
    have he : F.toFun (I (a,x.val)) = F.toFun (I (a,y.val)) :=
      Prod.ext ((hproj a x).trans (hproj a y).symm) hxy
    have hpoints := F.fibre_injective (a,p)
      ⟨hmem a x.val x.property,rfl⟩ ⟨hmem a y.val y.property,rfl⟩ he
    exact Subtype.ext (congrArg (fun z : PullbackTotal
      (tangentMicrobundle (E:=E) (M:=P)) (ContinuousMap.snd : C(A×P,P)) ↦ z.val.2.2) hpoints)
  have hgcont (a : A) : Continuous (fun x : U ↦ g (a,x)) :=
    g.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨U,hU,hp,g,?_,?_,?_⟩
  · intro a
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap (hgcont a) (hginj a)
    intro B hB
    let B' : Set P := Subtype.val '' B
    have hB' : IsOpen B' := hU.isOpenMap_subtype_val B hB
    have hBU : B'⊆U := by rintro x ⟨y,_,rfl⟩;exact y.property
    let v : P→E := fun x ↦ (F.toFun (I (a,x))).2
    have hv : ContinuousOn v U := by
      exact continuous_snd.comp_continuousOn
        (F.continuousOn_toFun.comp (I.continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn (fun x hx ↦ hmem a x hx))
    have hvinj : InjOn v U := by
      intro x hx y hy he
      have he' : g (a,⟨x,hx⟩) = g (a,⟨y,hy⟩) := he
      exact congrArg Subtype.val (hginj a he')
    have hopen := DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn
      (E:=E) hB' (hv.mono hBU) (hvinj.mono hBU)
    have he : (fun x : U ↦ g (a,x)) '' B = v '' B' := by
      rw [←image_comp]
      rfl
    rwa [he]
  · intro a
    have he := F.map_section (a,p)
    exact congrArg Prod.snd he
  · intro a x
    exact ⟨hmem a x.val x.property,hvalue a x⟩

end PunctureSmoothing.Microbundle
