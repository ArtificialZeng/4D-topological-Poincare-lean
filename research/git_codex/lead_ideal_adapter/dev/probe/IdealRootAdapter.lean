import IdealParameterAdapter

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealAdapter
open Set Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDesignDecomposition
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

variable (T : LevelTree)

theorem finiteMap_boundary (D : ℕ) (a : Parameters) (ha : a ∈ boundaryP) : finiteMap T D a = a := by
  apply finiteMap_off
  intro hm
  have hh := nodeSupport_norm_lt hm
  change ‖(a.2 : ℂ)‖ = 2 at ha
  linarith

def rootFiniteMap (D : ℕ) : BoundarySphere (rootN T) ≃ₜ BoundarySphere (rootN T) :=
  Classical.choose (exists_lift (rootN T) (finiteMap T D) (finiteMap_boundary T D))

theorem rootFiniteMap_attach (D : ℕ) (x : BoundarySphere (rootN T))
    (hx : ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖ = FiniteKinkPorts.outerRadius (rootN T)) :
    rootFiniteMap T D x = x :=
  (Classical.choose_spec (exists_lift (rootN T) (finiteMap T D) (finiteMap_boundary T D))).1 x hx

theorem rootFiniteMap_coface (D : ℕ) (a : Parameters) :
    rootFiniteMap T D (rootCoface T a) = rootCoface T (finiteMap T D a) :=
  (Classical.choose_spec (exists_lift (rootN T) (finiteMap T D) (finiteMap_boundary T D))).2 a

theorem rootFiniteMap_comp (D : ℕ) :
    rootFiniteMap T D ∘ rootCoface T = rootCoface T ∘ finiteMap T D := funext (rootFiniteMap_coface T D)

theorem rootIdealTubes_eq (D : ℕ) : rootIdealTubes T D = rootCoface T '' idealTubes T D := by
  rw [rootIdealTubes, idealTubes, image_iUnion]
  rfl

theorem rootFiniteMap_image_tube (D d : ℕ) (hd : d ≤ D) (w : Vertex T d) :
    rootFiniteMap T D '' rootStandardTube T d w = rootIdealTube T d w := by
  change rootFiniteMap T D '' range (standardPoint T d w) = rootCoface T '' idealTube T d w
  rw [range_standardPoint, ← image_comp, rootFiniteMap_comp, image_comp]
  exact congrArg (fun S => rootCoface T '' S) (finiteMap_image T D d hd w)

theorem rootFiniteMap_image (D : ℕ) : rootFiniteMap T D '' rootStdTubes T D = rootIdealTubes T D := by
  rw [rootStdTubes, image_iUnion, rootIdealTubes]
  exact iUnion_congr fun w => rootFiniteMap_image_tube T D D le_rfl w

theorem rootFiniteMap_off (D : ℕ) (y : BoundarySphere (rootN T)) (hy : y ∉ rootSupport T) :
    rootFiniteMap T D y = y := by
  rcases y.2 with hb | hn
  · exact rootFiniteMap_attach T D y hb
  · let c := cofaceInv (rootN T) ⟨y, hn⟩
    have hyc : y = rootCoface T c := (congrArg Subtype.val (cofaceMap_cofaceInv _ ⟨y, hn⟩)).symm
    have hc : c ∉ parameterSupport T := fun h => hy ⟨c, h, hyc.symm⟩
    rw [hyc, rootFiniteMap_coface, finiteMap_off T D c hc]

theorem rootFiniteMap_zero : rootFiniteMap T 0 = Homeomorph.refl (BoundarySphere (rootN T)) := by
  apply Homeomorph.ext
  intro y
  rcases y.2 with hb | hn
  · exact rootFiniteMap_attach T 0 y hb
  · let c := cofaceInv (rootN T) ⟨y, hn⟩
    have hyc : y = rootCoface T c := (congrArg Subtype.val (cofaceMap_cofaceInv _ ⟨y, hn⟩)).symm
    rw [hyc, rootFiniteMap_coface]
    rfl

theorem rootFiniteMap_support (D : ℕ) (y : BoundarySphere (rootN T)) (hy : y ∉ rootIdealTubes T D) :
    rootFiniteMap T (D + 1) ((rootFiniteMap T D).symm y) = y := by
  rcases y.2 with hb | hn
  · rw [(Homeomorph.symm_apply_eq _).mpr (rootFiniteMap_attach T D y hb).symm, rootFiniteMap_attach T (D + 1) y hb]
  · let c := cofaceInv (rootN T) ⟨y, hn⟩
    have hyc : y = rootCoface T c := (congrArg Subtype.val (cofaceMap_cofaceInv _ ⟨y, hn⟩)).symm
    have hc : c ∉ idealTubes T D := by
      intro hm
      apply hy
      rw [hyc, rootIdealTubes_eq]
      exact ⟨c, hm, rfl⟩
    have hi : (rootFiniteMap T D).symm y = rootCoface T ((finiteMap T D).symm c) := by
      rw [Homeomorph.symm_apply_eq, rootFiniteMap_coface, Homeomorph.apply_symm_apply, hyc]
    have hs : finiteMap T (D + 1) ((finiteMap T D).symm c) = c := (parameterFamily T).support D c hc
    rw [hi, rootFiniteMap_coface, hs, hyc]

theorem rootIdealTube_nest (D : ℕ) (w : Vertex T (D + 1)) :
    rootIdealTube T (D + 1) w ⊆ rootIdealTube T D (parent T D w) := image_mono (idealTube_nest T D w)

def rootAdapterFamily : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)) where
  G := rootFiniteMap T
  A := rootStdTubes T
  S := rootIdealTubes T
  isClosed_A := isClosed_rootStdTubes T
  isClosed_S D := isClosed_iUnion_of_finite fun w =>
    ((idealTube_compact T D w).image (continuous_rootCoface T)).isClosed
  A_succ := rootStdTubes_succ T
  S_succ D := by
    intro x hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨parent T D w, rootIdealTube_nest T D w hw⟩
  image := rootFiniteMap_image T
  support := rootFiniteMap_support T

theorem rootAdapter : IsRootAdapter T (rootAdapterFamily T) where
  source_stages _ := rfl
  target_stages _ := rfl
  zero := rootFiniteMap_zero T
  off_support := rootFiniteMap_off T
  tubes := {
    finite := fun _ => inferInstance
    A_eq := fun _ => rfl
    S_eq := fun _ => rfl
    isCompact_tA := fun D w => (root_isTubeData T).isCompact_tS D w
    isCompact_tS := fun D w => (idealTube_compact T D w).image (continuous_rootCoface T)
    disjoint_tA := fun D w w' h => (root_isTubeData T).disjoint_tS D w w' h
    disjoint_tS := by
      intro D w w' h
      rw [rootIdealTube, rootIdealTube, disjoint_image_iff (injective_rootCoface T)]
      exact idealTube_disjoint T D w w' h
    nest_A := fun D w => (root_isTubeData T).nest_S D w
    nest_S := rootIdealTube_nest T
    image := rootFiniteMap_image_tube T }

/-- The exact frozen tube adapter, on Parameters AND the original root sphere. -/
theorem treeTubeAdapter_holds : treeTubeAdapterTarget := fun T =>
  ⟨parameterFamily T, parameterAdapter T, rootAdapterFamily T, rootAdapter T, rootFiniteMap_coface T⟩

end Poincare4D.IdealAdapter
