import FormalSpatialGerms

/-! Continuous parameter pullback of actual formal spatial germs. The ambient
tangent microbundle and the physical fibre point are unchanged. Sources are
the exact inverse images under the commuting-base pullback map. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle LashofFormalRebase

namespace LashofFormalSpatialGerms

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {P P' P'' M Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace P''] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] {X K : Set M}

/-- Change only the parameter in the original spatial base. -/
def parameterBase (a : C(P', P)) (U : TopologicalSpace.Opens M) : C(P' × U, P × U) :=
  ⟨fun z => (a z.1, z.2), (a.continuous.comp continuous_fst).prodMk continuous_snd⟩

/-- Change the parameter tag while retaining the ambient tangent fibre point. -/
def parameterTotal (a : C(P', P)) (U : TopologicalSpace.Opens M) :
    C(FamilyTotal (E := E) P' M U, FamilyTotal (E := E) P M U) :=
  rebasePoint (tangentMicrobundle (E := E) (M := M))
    (spatialProjection P U) (spatialProjection P' U) (parameterBase a U) (fun _ => rfl)

@[simp]
theorem parameterTotal_section (a : C(P', P)) (U : TopologicalSpace.Opens M)
    (b : P' × U) :
    parameterTotal (E := E) a U ((FamilyBundle (E := E) P' M U).sectionMap b) =
      (FamilyBundle (E := E) P M U).sectionMap (parameterBase a U b) :=
  rebasePoint_section _ _ _ _ _ _

@[simp]
theorem parameterTotal_id (U : TopologicalSpace.Opens M)
    (z : FamilyTotal (E := E) P M U) :
    parameterTotal (E := E) (ContinuousMap.id P) U z = z := by
  apply Subtype.ext
  rfl

theorem parameterTotal_comp (a : C(P', P)) (b : C(P'', P'))
    (U : TopologicalSpace.Opens M) (z : FamilyTotal (E := E) P'' M U) :
    parameterTotal (E := E) a U (parameterTotal (E := E) b U z) =
      parameterTotal (E := E) (a.comp b) U z := by
  apply Subtype.ext
  rfl

/-- Parameter pullback commutes with shrinking the spatial base. -/
theorem parameterTotal_totalInclusion (a : C(P', P))
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (z : FamilyTotal (E := E) P' M V) :
    parameterTotal (E := E) a U (totalInclusion (E := E) hVU z) =
      totalInclusion (E := E) hVU (parameterTotal (E := E) a V z) := by
  apply Subtype.ext
  rfl

/-- Pull back an actual representative, with exactly the inverse-image source. -/
def FormalRepresentative.reparam (F : FormalRepresentative (E := E) P M Q X)
    (a : C(P', P)) : FormalRepresentative (E := E) P' M Q X where
  domain := F.domain
  contains := F.contains
  base := F.base.comp (parameterBase a F.domain)
  map := rebaseRepresentative (tangentMicrobundle (E := E) (M := M))
    (tangentMicrobundle (E := E) (M := Q))
    (spatialProjection P F.domain) (spatialProjection P' F.domain)
    (parameterBase a F.domain) (fun _ => rfl) F.base F.map

@[simp]
theorem FormalRepresentative.reparam_source (F : FormalRepresentative (E := E) P M Q X)
    (a : C(P', P)) :
    (F.reparam a).map.source = parameterTotal (E := E) a F.domain ⁻¹' F.map.source := rfl

@[simp]
theorem FormalRepresentative.reparam_apply (F : FormalRepresentative (E := E) P M Q X)
    (a : C(P', P)) (z : FamilyTotal (E := E) P' M F.domain) :
    (F.reparam a).map.toFun z = F.map.toFun (parameterTotal (E := E) a F.domain z) := rfl

/-- One original uniform spatial witness pulls back to one witness for all
new parameters; no injectivity or compactness of the parameter map is used. -/
theorem UniformlyAgree.reparam {F G : FormalRepresentative (E := E) P M Q X}
    (h : UniformlyAgree F G) (a : C(P', P)) :
    UniformlyAgree (F.reparam a) (G.reparam a) := by
  obtain ⟨W, hXW, hWF, hWG, S, hS, hs, he⟩ := h
  let J := parameterTotal (E := E) a W
  refine ⟨W, hXW, hWF, hWG, J ⁻¹' S, hS.preimage J.continuous, ?_, ?_⟩
  · intro b
    change parameterTotal (E := E) a W ((FamilyBundle (E := E) P' M W).sectionMap b) ∈ S
    rw [parameterTotal_section]
    exact hs _
  · intro z hz
    have hz' := he (J z) hz
    change parameterTotal (E := E) a F.domain (totalInclusion (E := E) hWF z) ∈ F.map.source ∧
      parameterTotal (E := E) a G.domain (totalInclusion (E := E) hWG z) ∈ G.map.source ∧
      F.map.toFun (parameterTotal (E := E) a F.domain (totalInclusion (E := E) hWF z)) =
        G.map.toFun (parameterTotal (E := E) a G.domain (totalInclusion (E := E) hWG z))
    rw [parameterTotal_totalInclusion, parameterTotal_totalInclusion]
    exact hz'

/-- The genuine contravariant parameter action on the formal germ quotient. -/
def reparam (F : FormalGerm (E := E) P M Q X) (a : C(P', P)) :
    FormalGerm (E := E) P' M Q X :=
  Quotient.map (fun F => F.reparam a) (fun _ _ h => UniformlyAgree.reparam h a) F

@[simp]
theorem reparam_germ (F : FormalRepresentative (E := E) P M Q X) (a : C(P', P)) :
    reparam (germ F) a = germ (F.reparam a) := rfl

theorem reparam_id (F : FormalGerm (E := E) P M Q X) :
    reparam F (ContinuousMap.id P) = F := by
  induction F using Quotient.inductionOn with
  | h F =>
    apply Quotient.sound
    refine ⟨F.domain, F.contains, le_rfl, le_rfl, F.map.source,
      F.map.open_source, F.map.section_mem_source, ?_⟩
    intro z hz
    simp only [totalInclusion_id, FormalRepresentative.reparam_source,
      FormalRepresentative.reparam_apply, Set.mem_preimage, parameterTotal_id]
    exact ⟨hz, hz, rfl⟩

theorem reparam_comp (F : FormalGerm (E := E) P M Q X)
    (a : C(P', P)) (b : C(P'', P')) :
    reparam (reparam F a) b = reparam F (a.comp b) := by
  induction F using Quotient.inductionOn with
  | h F =>
    apply Quotient.sound
    let J := parameterTotal (E := E) (a.comp b) F.domain
    refine ⟨F.domain, F.contains, le_rfl, le_rfl, J ⁻¹' F.map.source,
      F.map.open_source.preimage J.continuous, ?_, ?_⟩
    · intro z
      change parameterTotal (E := E) (a.comp b) F.domain
        ((FamilyBundle (E := E) P'' M F.domain).sectionMap z) ∈ F.map.source
      rw [parameterTotal_section]
      exact F.map.section_mem_source _
    · intro z hz
      simp only [totalInclusion_id, FormalRepresentative.reparam_source,
        FormalRepresentative.reparam_apply, Set.mem_preimage, parameterTotal_comp]
      exact ⟨hz, hz, rfl⟩

/-- Spatial restriction and arbitrary continuous parameter pullback commute
on the same original formal germ. -/
theorem restrict_reparam (hXK : X ⊆ K) (F : FormalGerm (E := E) P M Q K)
    (a : C(P', P)) :
    restrict hXK (reparam F a) = reparam (restrict hXK F) a := by
  induction F using Quotient.inductionOn with
  | h F => rfl

end LashofFormalSpatialGerms

#print axioms LashofFormalSpatialGerms.FormalRepresentative.reparam
#print axioms LashofFormalSpatialGerms.UniformlyAgree.reparam
#print axioms LashofFormalSpatialGerms.reparam
#print axioms LashofFormalSpatialGerms.reparam_id
#print axioms LashofFormalSpatialGerms.reparam_comp
#print axioms LashofFormalSpatialGerms.restrict_reparam
