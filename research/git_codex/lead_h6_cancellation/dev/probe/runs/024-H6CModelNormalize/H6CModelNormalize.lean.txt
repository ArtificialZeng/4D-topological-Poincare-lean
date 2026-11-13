import H6CPair
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.Section10H6
open Section10Skeleton ProperCobordism
open DifferentialGeometry.Topology (Disk)

/-- The double of a two-disk with its boundary points identified by identity. -/
def doubleDiskRelation : Disk 2 ⊕ Disk 2 → Disk 2 ⊕ Disk 2 → Prop
  | .inl c,.inl d => c = d
  | .inr c,.inr d => c = d
  | .inl c,.inr d => c = d ∧ ‖c.val‖ = 1
  | .inr c,.inl d => c = d ∧ ‖c.val‖ = 1

def doubleDiskSetoid : Setoid (Disk 2 ⊕ Disk 2) where
  r := doubleDiskRelation
  iseqv := by
    constructor
    · intro x; cases x <;> exact rfl
    · intro x y h
      cases x <;> cases y <;> simp_all [doubleDiskRelation] <;> aesop
    · intro x y z h h'
      cases x <;> cases y <;> cases z <;> simp_all [doubleDiskRelation] <;> aesop

/-- Precisely the explicit tameness data present in the frozen presentation. -/
structure TameSpherePair where
  first : C(Disk 2,S2)
  second : C(Disk 2,S2)
  first_embedding : IsEmbedding first
  second_embedding : IsEmbedding second
  cover : range first ∪ range second = univ
  seam : ∀ c : Disk 2, ‖c.val‖ = 1 → first c = second c
  glue : ∀ c d : Disk 2, first c = second d → ‖c.val‖ = 1 ∧ d = c

def TameSpherePair.map (A : TameSpherePair) : Disk 2 ⊕ Disk 2 → S2 :=
  Sum.elim A.first A.second

theorem TameSpherePair.map_kernel (A : TameSpherePair) (x y : Disk 2 ⊕ Disk 2) :
    doubleDiskRelation x y ↔ A.map x = A.map y := by
  cases x with
  | inl c =>
    cases y with
    | inl d =>
      change c = d ↔ A.first c = A.first d
      exact ⟨fun h => congrArg A.first h, fun h => A.first_embedding.injective h⟩
    | inr d =>
      constructor
      · rintro ⟨rfl,h⟩; exact A.seam c h
      · intro h
        obtain ⟨hc,hd⟩ := A.glue c d h
        exact ⟨hd.symm,hc⟩
  | inr c =>
    cases y with
    | inl d =>
      constructor
      · rintro ⟨rfl,h⟩; exact (A.seam c h).symm
      · intro h
        obtain ⟨hd,hc⟩ := A.glue d c h.symm
        exact ⟨hc,hc.symm ▸ hd⟩
    | inr d =>
      change c = d ↔ A.second c = A.second d
      exact ⟨fun h => congrArg A.second h, fun h => A.second_embedding.injective h⟩

def TameSpherePair.quotientMap (A : TameSpherePair) : Quotient doubleDiskSetoid → S2 :=
  Quotient.lift A.map (fun x y h => (A.map_kernel x y).1 h)

theorem TameSpherePair.quotientMap_bijective (A : TameSpherePair) : Bijective A.quotientMap := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
        intro h
        exact Quotient.sound ((A.map_kernel x y).2 h)
  · intro s
    have hs : s ∈ range A.first ∪ range A.second := by rw [A.cover]; exact mem_univ s
    rcases hs with ⟨c,rfl⟩ | ⟨c,rfl⟩
    · exact ⟨Quotient.mk _ (.inl c),rfl⟩
    · exact ⟨Quotient.mk _ (.inr c),rfl⟩

/-- Each explicitly tame sphere is the same boundary double, with both disk maps marked. -/
def TameSpherePair.doubleHomeomorph (A : TameSpherePair) : Quotient doubleDiskSetoid ≃ₜ S2 := by
  have hc : Continuous A.map := continuous_sum_dom.2 ⟨A.first.continuous,A.second.continuous⟩
  exact (hc.quotient_lift _).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective A.quotientMap A.quotientMap_bijective)

@[simp] theorem TameSpherePair.doubleHomeomorph_first (A : TameSpherePair) (c : Disk 2) :
    A.doubleHomeomorph (Quotient.mk _ (.inl c)) = A.first c := rfl
@[simp] theorem TameSpherePair.doubleHomeomorph_second (A : TameSpherePair) (c : Disk 2) :
    A.doubleHomeomorph (Quotient.mk _ (.inr c)) = A.second c := rfl

/-- Change between any two explicitly tame patch systems, preserving disk parameters. -/
def TameSpherePair.change (A B : TameSpherePair) : S2 ≃ₜ S2 :=
  A.doubleHomeomorph.symm.trans B.doubleHomeomorph

@[simp] theorem TameSpherePair.change_first (A B : TameSpherePair) (c : Disk 2) :
    A.change B (A.first c) = B.first c := by
  change B.doubleHomeomorph (A.doubleHomeomorph.symm (A.first c)) = B.first c
  rw [← A.doubleHomeomorph_first c,Homeomorph.symm_apply_apply]
  rfl
@[simp] theorem TameSpherePair.change_second (A B : TameSpherePair) (c : Disk 2) :
    A.change B (A.second c) = B.second c := by
  change B.doubleHomeomorph (A.doubleHomeomorph.symm (A.second c)) = B.second c
  rw [← A.doubleHomeomorph_second c,Homeomorph.symm_apply_apply]
  rfl

variable {P : Type} [TopologicalSpace P] {U : Opens P} {Z : RelTriad U}

def CancellingPresentation.acrossPair (D : CancellingPresentation Z) (k : Fin D.three) :
    TameSpherePair where
  first := D.across k
  second := D.acrossCo k
  first_embedding := D.across_embedding k
  second_embedding := D.acrossCo_embedding k
  cover := D.across_cover k
  seam := D.across_seam k
  glue := D.across_glue k

def CancellingPresentation.alongPair (D : CancellingPresentation Z) (k : Fin D.three) :
    TameSpherePair where
  first := D.along k
  second := D.alongCo k
  first_embedding := D.along_embedding k
  second_embedding := D.alongCo_embedding k
  cover := D.along_cover k
  seam := D.along_seam k
  glue := D.along_glue k
end Poincare4D.Section10H6
