import R11FDirectCoreClock
import R11FProtectedCrossings

noncomputable section

namespace Poincare4D.R11F.R3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {C : CanonicalReturns seed}

theorem canonical_plus_unchanged_arc_crossing (b : CanonicalBAction C)
    (i : ℕ) (c : (canonicalR3World C).P i) (s : Sphere2)
    (hf : (canonicalR3World C).rawA i c s ∉ (b.Bmove i).support)
    (ht : (canonicalR3World C).rawA i c s ∉ (C.h3.toR3.a.bsys i).dTubes) :
    ∃ t : ℝ, (∀ u : unitInterval,
      (u.val*t,plusSource (canonicalR3World C) b i c s) ∈ C.joint.flowExport.flow.domain) ∧
      let p := C.joint.flowExport.flow.map t (plusSource (canonicalR3World C) b i c s)
      p ∈ C.h3.toR3.T.M2 i ∧
        (p ∉ (b.Bmove i).support → p ∈ (canonicalR3World C).movedA b i (Sum.inr (Sum.inl c))) := by
  let Pk := C.h3.toR3
  let K := Pk.a.ksrc i
  let j := K.plusIndex c
  let a := ((Pk.a.bsys i).a j s).val
  let e := (b.Bmove i).map 1
  have hsrc : plusSource (canonicalR3World C) b i c s = a := by
    change e.symm a = a
    exact e.symm_apply_eq.mpr ((b.Bmove i).fixed_outside 1 a hf).symm
  let q : K.plusCore := ⟨a,(Pk.prov.1.1 i).plus_keeps_a j s ht⟩
  let k := K.plusIso q
  have hk : ConnectedComponents.mk k = c := K.plusIndex.injective
    ((Pk.prov.1.1 i).plus_label j s q.property)
  let y : Section10SkeletonR2.ComponentDomain (Pk.T.K.plus i) c := ⟨k,hk⟩
  obtain ⟨D⟩ := Pk.prov.1.2.2.2.1 i
  refine ⟨D.plus.time q,fun u => hsrc.symm ▸ D.plus.segment u q,?_⟩
  dsimp only
  rw [hsrc,← D.plus.arrive q]
  let p := (Pk.T.Xsystem i).pushPlus k
  change p.val ∈ Pk.T.M2 i ∧ _
  refine ⟨Pk.T.M1inM2 i p.property,fun hp => ?_⟩
  change p.val ∈ e '' (Pk.T.withPostPass Pk.X).Xascending i (Sum.inr (Sum.inl c))
  refine ⟨p.val,?_,(b.Bmove i).fixed_outside 1 p.val hp⟩
  exact ⟨p,⟨y,rfl⟩,rfl⟩

theorem canonical_minus_unchanged_arc_crossing (b : CanonicalBAction C)
    (i : ℕ) (c : (canonicalR3World C).M i) (s : Sphere2)
    (h : let p := ((C.h3.toR3.a.bsys (i+1)).d
      ((C.h3.toR3.a.ksrc (i+1)).minusIndex c) s).val
      p ∉ (b.whitney (i+1)).support ∧ p ∉ (C.h3.toR3.a.bsys (i+1)).aTubes) :
    ∃ t : ℝ, (∀ u : unitInterval,
      (u.val*t,minusSource (canonicalR3World C) b i c s) ∈ C.joint.flowExport.flow.domain) ∧
      let p := C.joint.flowExport.flow.map t (minusSource (canonicalR3World C) b i c s)
      p ∈ C.h3.toR3.T.M2 i ∧
        (p ∉ (b.Bmove (i+1)).support → p ∈ (canonicalR3World C).movedA b i (Sum.inr (Sum.inr c))) := by
  let Pk := C.h3.toR3
  let K := Pk.a.ksrc (i+1)
  let j := K.minusIndex c
  let bios := Pk.a.bsys (i+1)
  let z := (((C.blueprint.core.raw.Bhandles (i+1)).descending j) s).val
  let a := (bios.d j s).val
  have htime : secondHalf (1 : unitInterval) = 1 := by
    apply Subtype.ext
    norm_num [secondHalf]
  have hsrc : minusSource (canonicalR3World C) b i c s = a := by
    change ((b.Bmove (i+1)).map 1) z = a
    rw [← htime,b.half_whitney,← bios.d_eq j s]
    exact (b.whitney (i+1)).fixed_outside 1 a h.1
  let q : K.minusCore := ⟨a,(Pk.prov.1.1 (i+1)).minus_keeps_d j s h.2⟩
  let k := K.minusIso q
  have hk : ConnectedComponents.mk k = c := K.minusIndex.injective
    ((Pk.prov.1.1 (i+1)).minus_label j s q.property)
  let y : Section10SkeletonR2.ComponentDomain (Pk.T.K.minus (i+1)) c := ⟨k,hk⟩
  obtain ⟨D⟩ := Pk.prov.1.2.2.2.1 i
  refine ⟨D.minus.time q,fun u => hsrc.symm ▸ D.minus.segment u q,?_⟩
  dsimp only
  rw [hsrc,← D.minus.arrive q]
  let p := (Pk.T.Xsystem i).pushMinus k
  change p.val ∈ Pk.T.M2 i ∧ _
  refine ⟨Pk.T.M1inM2 i p.property,fun hp => ?_⟩
  change p.val ∈ ((b.Bmove (i+1)).map 1) '' (Pk.T.withPostPass Pk.X).Xascending i (Sum.inr (Sum.inr c))
  refine ⟨p.val,?_,(b.Bmove (i+1)).fixed_outside 1 p.val hp⟩
  exact ⟨p,⟨y,rfl⟩,rfl⟩

end Poincare4D.R11F.R3
