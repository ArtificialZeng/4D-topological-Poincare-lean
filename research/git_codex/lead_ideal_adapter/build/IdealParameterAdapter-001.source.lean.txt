import IdealOneStepAdapter
import IdealStandardPasting

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealAdapter
open Set Metric Function
open Poincare4D.IdealDesign
open Poincare4D.ActualDesignOpenCharts
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDesignDecomposition
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)
open Poincare4D.BingShrinking.Whitehead (stageT)

variable {n : ℕ}

def nodePhase (sign : Fin n → Bool) : ℂ → ℝ := Classical.choose (oneStepAdapter_holds n sign)
def nodeShear (sign : Fin n → Bool) : TorusAmbient ≃ₜ TorusAmbient :=
  Classical.choose (Classical.choose_spec (oneStepAdapter_holds n sign))
theorem node_spec (sign : Fin n → Bool) : IsOneStepAdapter sign (nodePhase sign) (nodeShear sign) :=
  Classical.choose_spec (Classical.choose_spec (oneStepAdapter_holds n sign))

/-- Inverse shear on the closed parameter frame. -/
def node (sign : Fin n → Bool) : Parameters ≃ₜ Parameters where
  toFun a := (a.1 - ((nodePhase sign (a.2 : ℂ) : ℝ) : Real.Angle), a.2)
  invFun a := (a.1 + ((nodePhase sign (a.2 : ℂ) : ℝ) : Real.Angle), a.2)
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp
  continuous_toFun := by have := (node_spec sign).continuous_lift; fun_prop
  continuous_invFun := by have := (node_spec sign).continuous_lift; fun_prop

theorem toPair_injective : Injective toPair := by
  intro a b h
  exact Prod.ext (congrArg (fun x : TorusAmbient => x.1) h) (Subtype.ext (congrArg (fun x : TorusAmbient => x.2) h))

theorem node_off (sign : Fin n → Bool) (a : Parameters) (ha : (a.2 : ℂ) ∉ nodeSupport n) : node sign a = a := by
  have he := (node_spec sign).off_blocks _ ha
  apply Prod.ext
  · change a.1 - ((nodePhase sign (a.2 : ℂ) : ℝ) : Real.Angle) = a.1
    rw [he]
    simp
  · rfl

theorem nodeSupport_norm_lt {Z : ℂ} (hZ : Z ∈ nodeSupport n) : ‖Z‖ < 2 := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hZ
  have hk' : ‖Z - childA k‖ < hostRadius n := by simpa [hostRadius, dist_eq_norm] using hk
  have ht := norm_sub_norm_le Z (childA k)
  have hh := host_collar k
  have hn : (0 : ℝ) < n + 1 := by positivity
  linarith [one_div_pos.mpr hn]

theorem node_boundary (sign : Fin n → Bool) (a : Parameters) (ha : a ∈ boundaryP) : node sign a = a := by
  apply node_off
  intro hm
  have ht := nodeSupport_norm_lt hm
  change ‖(a.2 : ℂ)‖ = 2 at ha
  linarith

theorem node_pattern (sign : Fin n → Bool) (k : Fin n) (a : Parameters) :
    toPair (node sign (stdPattern sign k a)) = idealStep sign k (toPair a) := by
  have h := (node_spec sign).factor k (toPair a) ⟨mem_univ _, a.2.2⟩
  rw [stepChart_toPair, (node_spec sign).apply_eq] at h
  have hs := congrArg Prod.snd h
  have hf := congrArg Prod.fst h
  apply Prod.ext
  · change (stdPattern sign k a).1 - ((nodePhase sign ((stdPattern sign k a).2 : ℂ) : ℝ) : Real.Angle) = _
    change ((stdPattern sign k a).2 : ℂ) = _ at hs
    change (stdPattern sign k a).1 = _ at hf
    rw [hs, hf, add_sub_cancel_right]
  · exact hs

theorem childCore_subset_support (k : Fin n) : childCore k ⊆ nodeSupport n := by
  intro Z hZ
  apply mem_iUnion.mpr
  refine ⟨k, ?_⟩
  have hz : ‖Z - childA k‖ ≤ 2 * childC (n := n) := by
    simpa only [childCore, mem_closedBall, dist_eq_norm] using hZ
  have hp := childC_pos (n := n)
  rw [mem_ball, dist_eq_norm]
  nlinarith

theorem standard_child_support (sign : Fin n → Bool) (k : Fin n) (a : Parameters) :
    ((stdPattern sign k a).2 : ℂ) ∈ nodeSupport n := by
  apply childCore_subset_support k
  change (toPair (stdPattern sign k a)).2 ∈ childCore k
  rw [← stepChart_toPair]
  change (idealStep sign k (toPair a)).2 ∈ childCore k
  rw [childCore, mem_closedBall, dist_eq_norm]
  have h := idealStep_sub_le (p := toPair a) sign k (mem_closedBall_zero_iff.mp a.2.2)
  have hp := childC_pos (n := n)
  nlinarith

variable (T : LevelTree)

theorem standard_one_support : stdTubes T 1 ⊆ parameterSupport T := by
  rintro a ha
  obtain ⟨w, b, rfl⟩ := mem_iUnion.mp ha
  have hv := rootVertex_unique T (T.children 0 w).1
  change ((stdPattern (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 b).2 : ℂ) ∈
    nodeSupport (T.kinkCount 0 (rootVertex T))
  rw [← hv]
  exact standard_child_support _ _ _

def delta (D : ℕ) : Parameters ≃ₜ Parameters :=
  Classical.choose (exists_standard_increment T D (fun w => node (T.sign D w)) (fun _w a ha => node_boundary _ a ha))

theorem delta_tube (D : ℕ) (w : Vertex T D) (a : Parameters) :
    delta T D (stdPath T D w a) = stdPath T D w (node (T.sign D w) a) :=
  (Classical.choose_spec (exists_standard_increment T D (fun w => node (T.sign D w)) (fun _w a ha => node_boundary _ a ha))).1 w a

theorem delta_off (D : ℕ) (a : Parameters) (ha : a ∉ stdTubes T D) : delta T D a = a :=
  (Classical.choose_spec (exists_standard_increment T D (fun w => node (T.sign D w)) (fun _w a ha => node_boundary _ a ha))).2 a ha

theorem delta_image (D d : ℕ) (hd : d ≤ D) (w : Vertex T d) :
    delta T D '' range (stdPath T d w) = range (stdPath T d w) :=
  standard_increment_image T D (fun w => node (T.sign D w)) (delta T D) (delta_tube T D) (delta_off T D) d hd w

/-- Corrections are precomposed, so their positions remain the standard tubes. -/
def finiteMap (D : ℕ) : Parameters ≃ₜ Parameters :=
  Nat.rec (Homeomorph.refl Parameters) (fun D G => (delta T D).trans G) D

theorem finiteMap_succ (D : ℕ) : finiteMap T (D + 1) = (delta T D).trans (finiteMap T D) := rfl

theorem finiteMap_deep : ∀ (D : ℕ) (w : Vertex T D) (a : Parameters),
    toPair (finiteMap T D (stdPath T D w a)) = pathMap (vertexPath T D w) (toPair a)
  | 0, _, _ => rfl
  | D + 1, w, a => by
    rw [finiteMap_succ, Homeomorph.trans_apply, stdPath_succ, comp_apply, delta_tube, finiteMap_deep, node_pattern]
    rw [vertexPath_succ, pathMap_append']
    change pathMap (vertexPath T D (parent T D w)) (idealStep (T.sign D (parent T D w)) (T.children D w).2 (toPair a)) =
      pathMap (vertexPath T D (parent T D w)) (stepMap (vertexStep T D w) (toPair a))
    unfold stepMap vertexStep idealStep
    rfl

theorem deep_image (D : ℕ) (w : Vertex T D) :
    finiteMap T D '' standardTube T D w = idealTube T D w := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨toPair a, ⟨mem_univ _, a.2.2⟩, (finiteMap_deep T D w a).symm⟩
  · rintro y ⟨x, hx, he⟩
    let a : Parameters := (x.1, ⟨x.2, hx.2⟩)
    refine ⟨stdPath T D w a, ⟨a, rfl⟩, ?_⟩
    apply toPair_injective
    rw [finiteMap_deep]
    exact he

theorem finiteMap_image : ∀ (D d : ℕ), d ≤ D → ∀ w : Vertex T d,
    finiteMap T D '' standardTube T d w = idealTube T d w
  | 0, d, hd, w => by obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd; exact deep_image T 0 w
  | D + 1, d, hd, w => by
    rcases Nat.lt_or_ge d (D + 1) with hlt | hge
    · have hD : d ≤ D := Nat.lt_succ_iff.mp hlt
      change (finiteMap T D ∘ delta T D) '' standardTube T d w = _
      rw [image_comp]
      change finiteMap T D '' (delta T D '' range (stdPath T d w)) = _
      rw [delta_image T D d hD]
      exact finiteMap_image D d hD w
    · have he : d = D + 1 := le_antisymm hd hge
      subst d
      exact deep_image T _ _

theorem finiteMap_image_stages (D : ℕ) : finiteMap T D '' stdTubes T D = idealTubes T D := by
  rw [stdTubes, image_iUnion, idealTubes]
  exact iUnion_congr fun w => finiteMap_image T D D le_rfl w

theorem idealTube_compact (D : ℕ) (w : Vertex T D) : IsCompact (idealTube T D w) := by
  rw [← deep_image]
  exact (isCompact_range (continuous_stdPath T D w)).image (finiteMap T D).continuous

theorem idealTube_disjoint (D : ℕ) (w w' : Vertex T D) (hne : w ≠ w') :
    Disjoint (idealTube T D w) (idealTube T D w') := by
  rw [← deep_image, ← deep_image, disjoint_image_iff (finiteMap T D).injective]
  exact disjoint_stdPath T D hne

theorem idealTube_nest (D : ℕ) (w : Vertex T (D + 1)) : idealTube T (D + 1) w ⊆ idealTube T D (parent T D w) := by
  rw [← finiteMap_image T (D + 1) (D + 1) le_rfl, ← finiteMap_image T (D + 1) D (Nat.le_succ D)]
  exact image_mono (range_stdPath_succ T D w)

theorem idealTubes_succ (D : ℕ) : idealTubes T (D + 1) ⊆ idealTubes T D := by
  intro x hx
  obtain ⟨w, hw⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨parent T D w, idealTube_nest T D w hw⟩

theorem finiteMap_off : ∀ (D : ℕ) (a : Parameters), a ∉ parameterSupport T → finiteMap T D a = a
  | 0, _, _ => rfl
  | D + 1, a, ha => by
    rw [finiteMap_succ, Homeomorph.trans_apply]
    have hd : delta T D a = a := by
      cases D with
      | zero =>
        have h := delta_tube T 0 (rootVertex T) a
        change delta T 0 a = node (T.sign 0 (rootVertex T)) a at h
        rw [h]
        exact node_off _ a ha
      | succ D =>
        apply delta_off
        intro hm
        have hs : stdTubes T (D + 1) ⊆ stdTubes T 1 :=
          (designFamily T).S_antitone (Nat.succ_le_succ (Nat.zero_le D))
        exact ha (standard_one_support T (hs hm))
    rw [hd, finiteMap_off D a ha]

def parameterFamily : SupportedFamily Parameters Parameters where
  G := finiteMap T
  A := stdTubes T
  S := idealTubes T
  isClosed_A := isClosed_stdTubes T
  isClosed_S D := isClosed_iUnion_of_finite fun w => (idealTube_compact T D w).isClosed
  A_succ := stdTubes_succ T
  S_succ := idealTubes_succ T
  image := finiteMap_image_stages T
  support D y hy := by
    have hx : (finiteMap T D).symm y ∉ stdTubes T D := by
      intro hx
      apply hy
      rw [← finiteMap_image_stages]
      exact ⟨(finiteMap T D).symm y, hx, (finiteMap T D).apply_symm_apply y⟩
    change finiteMap T D (delta T D ((finiteMap T D).symm y)) = y
    rw [delta_off T D _ hx, Homeomorph.apply_symm_apply]

theorem parameterAdapter : IsParameterAdapter T (parameterFamily T) where
  source_stages _ := rfl
  target_stages _ := rfl
  tubes := {
    finite := fun _ => inferInstance
    A_eq := fun _ => rfl
    S_eq := fun _ => rfl
    isCompact_tA := fun D w => isCompact_range (continuous_stdPath T D w)
    isCompact_tS := idealTube_compact T
    disjoint_tA := fun D _ _ h => disjoint_stdPath T D h
    disjoint_tS := idealTube_disjoint T
    nest_A := range_stdPath_succ T
    nest_S := idealTube_nest T
    image := finiteMap_image T }
  zero := rfl
  off_support := finiteMap_off T
  deepest := finiteMap_deep T

end Poincare4D.IdealAdapter
