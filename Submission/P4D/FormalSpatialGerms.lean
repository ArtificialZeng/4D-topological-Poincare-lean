import Submission.P4D.Port436
import Submission.P4D.RebaseRepresentative

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual formal spatial germs. Both the domain and the base map are genuine
data. Agreement uses one spatial neighborhood uniformly in the parameter,
and one open neighborhood of its whole zero section. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalRebase

namespace LashofFormalSpatialGerms

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]

/-- Projection to the original ambient physical point, without changing topology. -/
def spatialProjection (P : Type*) [TopologicalSpace P] {M : Type*}
    [TopologicalSpace M] (U : TopologicalSpace.Opens M) : C(P × U,M) :=
  ⟨fun z => z.2.val, continuous_subtype_val.comp continuous_snd⟩

/-- The restricted AMBIENT tangent microbundle; the fibre point still lies in M. -/
abbrev FamilyBundle (P M : Type*) [TopologicalSpace P] [TopologicalSpace M]
    [ChartedSpace E M] (U : TopologicalSpace.Opens M) :=
  pullback (tangentMicrobundle (E := E) (M := M)) (spatialProjection P U)

abbrev FamilyTotal (P M : Type*) [TopologicalSpace P] [TopologicalSpace M]
    [ChartedSpace E M] (U : TopologicalSpace.Opens M) :=
  PullbackTotal (tangentMicrobundle (E := E) (M := M)) (spatialProjection P U)

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q]

/-- Forget only the smaller spatial subtype in the parameter-base pair. -/
def baseInclusion {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : C(P × V,P × U) :=
  ⟨fun z => (z.1,⟨z.2.val,hVU z.2.property⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩

/-- Keep the actual ambient tangent pair while shrinking the spatial base. -/
def totalInclusion {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    C(FamilyTotal (E := E) P M V,FamilyTotal (E := E) P M U) :=
  rebasePoint (tangentMicrobundle (E := E) (M := M))
    (spatialProjection P U) (spatialProjection P V) (baseInclusion hVU) (fun _ => rfl)

@[simp]
theorem totalInclusion_section {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (b : P × V) :
    totalInclusion (E := E) hVU ((FamilyBundle (E := E) P M V).sectionMap b) =
      (FamilyBundle (E := E) P M U).sectionMap (baseInclusion hVU b) :=
  rebasePoint_section _ _ _ _ _ _

@[simp]
theorem totalInclusion_id (U : TopologicalSpace.Opens M)
    (z : FamilyTotal (E := E) P M U) :
    totalInclusion (E := E) (le_refl U) z = z := by
  apply Subtype.ext
  rfl

theorem totalInclusion_comp {U V W : TopologicalSpace.Opens M}
    (hVU : V ≤ U) (hWV : W ≤ V) (z : FamilyTotal (E := E) P M W) :
    totalInclusion (E := E) hVU (totalInclusion (E := E) hWV z) =
      totalInclusion (E := E) (hWV.trans hVU) z := by
  apply Subtype.ext
  rfl

/-- An actual formal representative near X, with its original base map and
canonical ambient tangent microbundles. No regular family or filler is a field. -/
structure FormalRepresentative (P M Q : Type*) [TopologicalSpace P]
    [TopologicalSpace M] [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q]
    (X : Set M) where
  domain : TopologicalSpace.Opens M
  contains : X ⊆ domain
  base : C(P × domain,Q)
  map : BundleMapRepresentative (FamilyBundle (E := E) P M domain)
    (tangentMicrobundle (E := E) (M := Q)) base

variable {X K : Set M}

/-- One common spatial neighborhood and one open agreement neighborhood of
its WHOLE section, uniformly over every original parameter. -/
def UniformlyAgree (F G : FormalRepresentative (E := E) P M Q X) : Prop :=
  ∃ (W : TopologicalSpace.Opens M) (_hXW : X ⊆ W)
    (hWF : W ≤ F.domain) (hWG : W ≤ G.domain)
    (S : Set (FamilyTotal (E := E) P M W)),
    IsOpen S ∧
    (∀ b : P × W, (FamilyBundle (E := E) P M W).sectionMap b ∈ S) ∧
    ∀ z ∈ S,
      totalInclusion (E := E) hWF z ∈ F.map.source ∧
      totalInclusion (E := E) hWG z ∈ G.map.source ∧
      F.map.toFun (totalInclusion (E := E) hWF z) =
        G.map.toFun (totalInclusion (E := E) hWG z)

theorem UniformlyAgree.refl (F : FormalRepresentative (E := E) P M Q X) :
    UniformlyAgree F F := by
  refine ⟨F.domain,F.contains,le_rfl,le_rfl,F.map.source,
    F.map.open_source,F.map.section_mem_source,?_⟩
  intro z hz
  rw [totalInclusion_id]
  exact ⟨hz,hz,rfl⟩

theorem UniformlyAgree.symm {F G : FormalRepresentative (E := E) P M Q X}
    (h : UniformlyAgree F G) : UniformlyAgree G F := by
  obtain ⟨W,hXW,hWF,hWG,S,hS,hs,he⟩ := h
  refine ⟨W,hXW,hWG,hWF,S,hS,hs,?_⟩
  intro z hz
  obtain ⟨hF,hG,hv⟩ := he z hz
  exact ⟨hG,hF,hv.symm⟩

theorem UniformlyAgree.trans {F G H : FormalRepresentative (E := E) P M Q X}
    (hFG : UniformlyAgree F G) (hGH : UniformlyAgree G H) : UniformlyAgree F H := by
  obtain ⟨W₁,hX₁,h₁F,h₁G,S₁,hS₁,hs₁,he₁⟩ := hFG
  obtain ⟨W₂,hX₂,h₂G,h₂H,S₂,hS₂,hs₂,he₂⟩ := hGH
  let W : TopologicalSpace.Opens M := W₁ ⊓ W₂
  have hW₁ : W ≤ W₁ := inf_le_left
  have hW₂ : W ≤ W₂ := inf_le_right
  let J₁ := totalInclusion (E := E) (P := P) hW₁
  let J₂ := totalInclusion (E := E) (P := P) hW₂
  let S : Set (FamilyTotal (E := E) P M W) := (J₁ ⁻¹' S₁) ∩ (J₂ ⁻¹' S₂)
  have hS : IsOpen S := (hS₁.preimage J₁.continuous).inter (hS₂.preimage J₂.continuous)
  have hs (b : P × W) : (FamilyBundle (E := E) P M W).sectionMap b ∈ S := by
    constructor
    · change totalInclusion (E := E) hW₁ ((FamilyBundle (E := E) P M W).sectionMap b) ∈ S₁
      rw [totalInclusion_section]
      exact hs₁ _
    · change totalInclusion (E := E) hW₂ ((FamilyBundle (E := E) P M W).sectionMap b) ∈ S₂
      rw [totalInclusion_section]
      exact hs₂ _
  refine ⟨W,(fun x hx => ⟨hX₁ hx,hX₂ hx⟩),hW₁.trans h₁F,hW₂.trans h₂H,S,hS,hs,?_⟩
  intro z hz
  have h₁ := he₁ (J₁ z) hz.1
  have h₂ := he₂ (J₂ z) hz.2
  dsimp only [J₁,J₂] at h₁ h₂
  simp only [totalInclusion_comp] at h₁ h₂
  exact ⟨h₁.1,h₂.2.1,h₁.2.2.trans h₂.2.2⟩

/-- The relation is actual source/value agreement, not an extension certificate. -/
def formalSetoid : Setoid (FormalRepresentative (E := E) P M Q X) where
  r := UniformlyAgree
  iseqv := ⟨UniformlyAgree.refl,fun h => h.symm,fun h₁ h₂ => h₁.trans h₂⟩

def FormalGerm (P M Q : Type*) [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q] (X : Set M) :=
  Quotient (formalSetoid (E := E) (P := P) (M := M) (Q := Q) (X := X))

def germ (F : FormalRepresentative (E := E) P M Q X) :
    FormalGerm (E := E) P M Q X := Quotient.mk _ F

theorem germ_eq_iff (F G : FormalRepresentative (E := E) P M Q X) :
    germ F = germ G ↔ UniformlyAgree F G := Quotient.eq

theorem exists_representative (F : FormalGerm (E := E) P M Q X) :
    ∃ R : FormalRepresentative (E := E) P M Q X, germ R = F := Quotient.exists_rep F

/-- Base-map equality follows at the whole section, and is not a global premise. -/
theorem exists_common_base_agreement {F G : FormalRepresentative (E := E) P M Q X}
    (h : UniformlyAgree F G) :
    ∃ (W : TopologicalSpace.Opens M) (_hXW : X ⊆ W)
      (hWF : W ≤ F.domain) (hWG : W ≤ G.domain),
      ∀ (p : P) (x : W),
        F.base (p,⟨x.val,hWF x.property⟩) = G.base (p,⟨x.val,hWG x.property⟩) := by
  obtain ⟨W,hXW,hWF,hWG,S,_hS,hs,he⟩ := h
  refine ⟨W,hXW,hWF,hWG,?_⟩
  intro p x
  have hval := (he ((FamilyBundle (E := E) P M W).sectionMap (p,x)) (hs (p,x))).2.2
  rw [totalInclusion_section,totalInclusion_section,F.map.map_section,G.map.map_section] at hval
  exact congrArg Prod.fst hval

theorem exists_common_base_agreement_of_eq {F G : FormalRepresentative (E := E) P M Q X}
    (h : germ F = germ G) :
    ∃ (W : TopologicalSpace.Opens M) (_hXW : X ⊆ W)
      (hWF : W ≤ F.domain) (hWG : W ≤ G.domain),
      ∀ (p : P) (x : W),
        F.base (p,⟨x.val,hWF x.property⟩) = G.base (p,⟨x.val,hWG x.property⟩) :=
  exists_common_base_agreement ((germ_eq_iff F G).mp h)

/-- Restrict only the spatial set of the germ; its physical representative stays original. -/
def restrictRepresentative (hXK : X ⊆ K)
    (F : FormalRepresentative (E := E) P M Q K) :
    FormalRepresentative (E := E) P M Q X :=
  ⟨F.domain,hXK.trans F.contains,F.base,F.map⟩

theorem restrict_agrees (hXK : X ⊆ K)
    {F G : FormalRepresentative (E := E) P M Q K} (h : UniformlyAgree F G) :
    UniformlyAgree (restrictRepresentative hXK F) (restrictRepresentative hXK G) := by
  obtain ⟨W,hKW,hWF,hWG,S,hS,hs,he⟩ := h
  exact ⟨W,hXK.trans hKW,hWF,hWG,S,hS,hs,he⟩

def restrict (hXK : X ⊆ K) (F : FormalGerm (E := E) P M Q K) :
    FormalGerm (E := E) P M Q X :=
  Quotient.map (restrictRepresentative hXK) (fun _ _ h => restrict_agrees hXK h) F

@[simp]
theorem restrict_germ (hXK : X ⊆ K) (F : FormalRepresentative (E := E) P M Q K) :
    restrict hXK (germ F) = germ (restrictRepresentative hXK F) := rfl

end LashofFormalSpatialGerms
