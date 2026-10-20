import TubeComplementCoordinates
import Mathlib.Topology.MetricSpace.ProperSpace

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function Topology TopologicalSpace

namespace Poincare4D.ClosedTubeComplementCoordinates
open CodimThreeCircleComplement

abbrev ClosedBall3 (s : ℝ) := Metric.closedBall (0 : E3) s
abbrev Annulus3 (s r : ℝ) := {x : E3 // s<‖x‖ ∧ ‖x‖<r}

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {r s : ℝ} (hsr : s<r) (O : Opens X) (T : (Ball3 r × Circle) ≃ₜ O)

/-- The literal inclusion of the closed normal ball into the SAME open ball. -/
def closedNormalInclusion (x : ClosedBall3 s) : Ball3 r :=
  ⟨x.val,(show ‖x.val‖≤s by
    simpa only [Metric.mem_closedBall,dist_zero_right] using x.property).trans_lt hsr⟩

theorem closedNormalInclusion_continuous : Continuous (closedNormalInclusion hsr) :=
  continuous_subtype_val.subtype_mk _

/-- No new circle or tube map is chosen: this is the given T on the closed ball. -/
def closedTubeMap (w : ClosedBall3 s × Circle) : X :=
  (T (closedNormalInclusion hsr w.1,w.2)).val

omit [T2Space X] in
theorem closedTubeMap_continuous : Continuous (closedTubeMap hsr O T) :=
  continuous_subtype_val.comp (T.continuous.comp
    (((closedNormalInclusion_continuous hsr).comp continuous_fst).prodMk continuous_snd))

/-- Actual compact closed-tube image under the literal given tube map. -/
def closedTubeSet : Set X := range (closedTubeMap hsr O T)

omit [T2Space X] in
theorem closedTubeSet_compact : IsCompact (closedTubeSet hsr O T) :=
  isCompact_range (closedTubeMap_continuous hsr O T)

theorem closedTubeSet_closed : IsClosed (closedTubeSet hsr O T) :=
  (closedTubeSet_compact hsr O T).isClosed

omit [T2Space X] in
theorem closedTubeSet_subset_tube : closedTubeSet hsr O T⊆O := by
  rintro _ ⟨w,rfl⟩
  exact (T (closedNormalInclusion hsr w.1,w.2)).property

omit [T2Space X] in
/-- Injectivity of the SAME T identifies exactly the original closed normal cut. -/
theorem tube_mem_closedTube_iff (w : Ball3 r × Circle) :
    (T w).val∈closedTubeSet hsr O T ↔ ‖w.1.val‖≤s := by
  constructor
  · rintro ⟨z,hz⟩
    have h : (closedNormalInclusion hsr z.1,z.2)=w := T.injective (Subtype.ext hz)
    have he : z.1.val=w.1.val := congrArg (fun q : Ball3 r × Circle=>q.1.val) h
    have hn : ‖z.1.val‖≤s := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using z.1.property
    simpa only [he] using hn
  · intro hw
    refine ⟨(⟨w.1.val,by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hw⟩,w.2),?_⟩
    rfl

omit [T2Space X] in
/-- In particular the unchanged given Circle zero section belongs to K_s. -/
theorem circleSet_subset_closedTubeSet (hs0 : 0≤s) :
    circleSet (hs0.trans_lt hsr) O T⊆closedTubeSet hsr O T := by
  rintro _ ⟨z,rfl⟩
  apply (tube_mem_closedTube_iff hsr O T _).mpr
  simpa only [normalZero,norm_zero] using hs0

def closedTubeExterior : Opens X :=
  ⟨(closedTubeSet hsr O T)ᶜ,(closedTubeSet_closed hsr O T).isOpen_compl⟩

/-- The actual open intersection, ordered as the closed-tube exterior then O. -/
def closedTubeOverlap : Opens X := closedTubeExterior hsr O T ⊓ O

theorem closedTubeExterior_union_tube :
    (closedTubeExterior hsr O T : Set X) ∪ O=univ := by
  ext x
  simp only [mem_union,mem_univ,iff_true]
  by_cases hx : x∈closedTubeSet hsr O T
  · exact Or.inr (closedTubeSet_subset_tube hsr O T hx)
  · exact Or.inl hx

theorem closedTubeOverlap_eq :
    (closedTubeOverlap hsr O T : Set X)=(closedTubeSet hsr O T)ᶜ∩O := rfl

/-- Literal annulus inclusion followed by T, keeping its Circle parameter. -/
def annulusToTube (w : Annulus3 s r × Circle) : closedTubeOverlap hsr O T := by
  let q : Ball3 r × Circle := (⟨w.1.val,w.1.property.2⟩,w.2)
  refine ⟨(T q).val,?_⟩
  change (T q).val∉closedTubeSet hsr O T ∧ (T q).val∈O
  constructor
  · intro h
    have hn := (tube_mem_closedTube_iff hsr O T q).mp h
    exact (not_le_of_gt w.1.property.1) hn
  · exact (T q).property

def tubeToAnnulus (x : closedTubeOverlap hsr O T) : Annulus3 s r × Circle :=
  let y := T.symm ⟨x.val,x.property.2⟩
  (⟨y.1.val,⟨lt_of_not_ge (by
      intro hn
      have hmem := (tube_mem_closedTube_iff hsr O T y).mpr hn
      have he : (T y).val=x.val := congrArg Subtype.val (T.apply_symm_apply _)
      rw [he] at hmem
      exact x.property.1 hmem),y.1.property⟩⟩,y.2)

theorem annulusToTube_continuous : Continuous (annulusToTube hsr O T) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp
    (T.continuous.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      continuous_snd))

theorem tubeToAnnulus_continuous : Continuous (tubeToAnnulus hsr O T) := by
  have h : Continuous (fun x : closedTubeOverlap hsr O T=>T.symm ⟨x.val,x.property.2⟩) :=
    T.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  exact ((continuous_subtype_val.comp (continuous_fst.comp h)).subtype_mk _).prodMk
    (continuous_snd.comp h)

/-- The actual exterior/tube overlap, with both inverse maps proved. -/
def annulusTubeHomeomorph : (Annulus3 s r × Circle) ≃ₜ closedTubeOverlap hsr O T where
  toFun := annulusToTube hsr O T
  invFun := tubeToAnnulus hsr O T
  left_inv w := by
    apply Prod.ext
    · apply Subtype.ext
      change (T.symm ⟨(T (⟨w.1.val,w.1.property.2⟩,w.2)).val,_⟩).1.val=w.1.val
      rw [T.symm_apply_apply]
    · change (T.symm ⟨(T (⟨w.1.val,w.1.property.2⟩,w.2)).val,_⟩).2=w.2
      rw [T.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    change (T (T.symm ⟨x.val,x.property.2⟩)).val=x.val
    exact congrArg Subtype.val (T.apply_symm_apply _)
  continuous_toFun := annulusToTube_continuous hsr O T
  continuous_invFun := tubeToAnnulus_continuous hsr O T

/-- The commuting square holds literally, inside the SAME original open O. -/
theorem annulusTube_inclusion (w : Annulus3 s r × Circle) :
    (⟨(annulusTubeHomeomorph hsr O T w).val,
      (annulusTubeHomeomorph hsr O T w).property.2⟩ : O)=
      T (⟨w.1.val,w.1.property.2⟩,w.2) := rfl

theorem annulusTube_inclusion_ambient (w : Annulus3 s r × Circle) :
    (annulusTubeHomeomorph hsr O T w).val=
      (T (⟨w.1.val,w.1.property.2⟩,w.2)).val := rfl

/-- All requested closed-tube exterior geometry, from actual T and 0≤s<r. -/
theorem closedTube_exterior_geometry (hs0 : 0≤s) :
    IsCompact (closedTubeSet hsr O T) ∧ IsClosed (closedTubeSet hsr O T) ∧
    closedTubeSet hsr O T⊆O ∧
    ((closedTubeSet hsr O T)ᶜ∪O=univ) ∧
    (∀w : Ball3 r × Circle,(T w).val∈closedTubeSet hsr O T ↔ ‖w.1.val‖≤s) ∧
    circleSet (hs0.trans_lt hsr) O T⊆closedTubeSet hsr O T :=
  ⟨closedTubeSet_compact hsr O T,closedTubeSet_closed hsr O T,
    closedTubeSet_subset_tube hsr O T,closedTubeExterior_union_tube hsr O T,
    tube_mem_closedTube_iff hsr O T,circleSet_subset_closedTubeSet hsr O T hs0⟩

end Poincare4D.ClosedTubeComplementCoordinates
