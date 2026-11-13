import R34Instances
import MeridianDisk

/-!
# LEAD-CL-THM51-R34, module 5: transfer of the proved meridian filling to the corrected carrier

The earlier theorem `ThreeStageMeridian.lemma41_meridian_filling` (claude `160623043`) lives on the
quotient `InfiniteCorrected.BlockUnion T` with the low spine `ThreeStageMeridian.lowSpine T` (cores and
the tracks of the actual strong deformation retraction).  This module proves:

* `spine_pullback` : under the actual comparison `InfiniteCorrected.homeomorph`, every point of the
  revision-3 low spine `lowerSpine (carriedSpines T 2) 1` comes from the earlier `lowSpine T`.
  The reason is literal: the accepted block cylinder IS the reversed retraction track.
* `secondMeridianFilling` : hence the earlier disk is a `CircleFilling` on the corrected carrier, for
  every tree without terminal vertices.
* `linearFilling` : the NONDEGENERATE honest instance on the unramified one-kink tower.

This does NOT prove `secondMeridianNullTarget` (whose hypothesis is only `LowNonterminal T 2`).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion homeomorph homeomorph_block)

/-- The actual comparison of the earlier carrier with the root handle. -/
def compare (T : LevelTree) (x : BlockUnion T) : Handle T := (homeomorph T x).val

theorem compare_injective (T : LevelTree) : Function.Injective (compare T) :=
  Subtype.val_injective.comp (homeomorph T).injective

theorem compare_block (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    compare T (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T d v p) =
      nodeBlock T d v p := homeomorph_block T d v p

theorem compare_continuous (T : LevelTree) : Continuous (compare T) :=
  continuous_subtype_val.comp (homeomorph T).continuous

/-- The generator circle depends on the child count only through its value at the port. -/
theorem attach_congr {n : ℕ} (s : Fin n → Bool) (k : Fin n) (n₁ n₂ : ℕ) (h : n₁ = n₂)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n₁)) :
    ∃ z' : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n₂),
      ExplicitFiniteGeneratorTubes.tube s k (FiniteOuterCoordinates.torusCoordinates n₁
        (ExplicitFiniteGeneratorTubes.radius s k) (ExplicitFiniteGeneratorTubes.radius_pos s k)
        (z,GlobalPlumbingCore.normalZero)) =
      ExplicitFiniteGeneratorTubes.tube s k (FiniteOuterCoordinates.torusCoordinates n₂
        (ExplicitFiniteGeneratorTubes.radius s k) (ExplicitFiniteGeneratorTubes.radius_pos s k)
        (z',GlobalPlumbingCore.normalZero)) := by
  subst h
  exact ⟨z,rfl⟩

/-- The accepted connecting cylinder is the reversed track of the actual retraction. -/
theorem connecting_track (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a))) (t : unitInterval) :
    connecting (carriedSpines T m) d a (z,t) =
      FiniteKinkRetraction.homotopyFun (T.sign d.val a.1)
        (unitInterval.symm t,generatorCircle T d.val a z) := by
  have he := (carriedSpines T m).edge_eq d a z
  rw [← he]
  rfl

/-- Every point of the revision-3 low spine `C₁₋₂` comes from the earlier low spine. -/
theorem spine_pullback (T : LevelTree) (x : BlockUnion T) (y : Stage T 2)
    (hy : y ∈ lowerSpine (carriedSpines T 2) 1) (hxy : compare T x = y.val) :
    x ∈ ThreeStageMeridian.lowSpine T := by
  rcases hy with hy | hy
  · obtain ⟨d,hd⟩ := mem_iUnion.mp hy
    obtain ⟨u,z,rfl⟩ := mem_iUnion.mp hd
    have hx : x = CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T d.val u
        (FiniteKinkCore.coreDisk (T.sign d.val u) z) :=
      compare_injective T (hxy.trans (compare_block T d.val u _).symm)
    rcases d with ⟨_ | _ | d,hlt⟩
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨u,_,mem_range_self z,hx.symm⟩))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨u,_,mem_range_self z,hx.symm⟩))
    · exact absurd hlt (by simp)
  · obtain ⟨d,hd⟩ := mem_iUnion.mp hy
    obtain ⟨a,⟨z,t⟩,rfl⟩ := mem_iUnion.mp hd
    rcases d with ⟨_ | d,hlt⟩
    · obtain ⟨w,rfl⟩ := (T.children 0).surjective a
      obtain ⟨z',hz'⟩ := attach_congr (T.sign 0 (T.children 0 w).1) (T.children 0 w).2
        (childCount T 0 (T.children 0 w)) (T.kinkCount 1 w)
        (by unfold childCount; rw [Equiv.symm_apply_apply]) z
      have hx : x = ThreeStageMeridian.attachCylinder T w (unitInterval.symm t,z') := by
        apply compare_injective T
        rw [hxy]
        change nodeBlock T 0 (T.children 0 w).1
            (connecting (carriedSpines T 2) ⟨0,by norm_num⟩ (T.children 0 w) (z,t)) =
          compare T (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 0
            (ThreeStageMeridian.parentOf T w) (ThreeStageMeridian.attachTrack T w (unitInterval.symm t,z')))
        rw [compare_block,connecting_track]
        exact congrArg (fun q => nodeBlock T 0 (T.children 0 w).1
          (FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w).1) (unitInterval.symm t,q))) hz'
      exact Or.inr (mem_iUnion.mpr ⟨w,_,hx.symm⟩)
    · exact absurd hlt (by simp)

theorem compare_mem_stage (T : LevelTree) (x : BlockUnion T) (hx : x ∈ ThreeStageMeridian.threeStagePrefix T) :
    compare T x ∈ stageSet T 2 := by
  obtain ⟨d,hd⟩ := mem_iUnion.mp hx
  obtain ⟨v,p,rfl⟩ := mem_iUnion.mp hd
  exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨v,p,(compare_block T d.val v p).symm⟩⟩

/-- The literal map `T₃ − C₁₋₂ (earlier carrier) → T₃ − C₁₋₂ (corrected carrier)`. -/
def transferMap (T : LevelTree) :
    C(ThreeStageMeridian.ThreeStageLowSpineComplement T,SpineComplement (carriedSpines T 2) 1) where
  toFun x := ⟨⟨compare T x.val,compare_mem_stage T x.val x.property.1⟩,
    fun hy => x.property.2 (spine_pullback T x.val _ hy rfl)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (compare_continuous T).comp continuous_subtype_val

/-- **Transfer.** The proved filling of the second-core meridian, on the corrected carrier. -/
theorem secondMeridianFilling (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) :
    Nonempty (CircleFilling (carriedSpines T 2) 1 (linkingCircle T 2 1 one_le_two v)) := by
  obtain ⟨F,hF⟩ := ThreeStageMeridian.lemma41_meridian_filling T hT v
  refine ⟨⟨(transferMap T).comp F,fun z => ?_⟩⟩
  apply Subtype.ext
  change compare T (F (rim z)).val = _
  have hz : F (rim z) = ThreeStageMeridian.secondCoreMeridian T v z := hF z
  rw [hz]
  exact compare_block T 1 v _

/-- **Honest nondegenerate instance**: the small linking circle to `C₂` of the unramified one-kink
tower bounds this disk in `T₃ − C₁₋₂`. -/
def linearFilling : CircleFilling (carriedSpines linearTree 2) 1
    (linkingCircle linearTree 2 1 one_le_two (0 : Fin 1)) :=
  Classical.choice (secondMeridianFilling linearTree linearTree_noTerminal (0 : Fin 1))

/-- The same disk in the six-stage tower: what the proof of Theorem 4.4 (p. 391 l. 1475–1476) uses. -/
def linearFillingSix : CircleFilling (carriedSpines linearTree 5) 1
    (linkingCircle linearTree 5 1 (by norm_num) (0 : Fin 1)) where
  disk := (complementStageMap (n := 2) (m := 5) (by norm_num) (carriedSpines linearTree 5) 1).comp
    linearFilling.disk
  boundary_eq := fun z => by
    change stageMap linearTree _ (linearFilling.disk (rim z)).val = _
    rw [linearFilling.boundary_eq z]
    rfl

end Poincare4D.Thm51Rows34
