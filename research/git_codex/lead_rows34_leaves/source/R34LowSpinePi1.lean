import R34SpineConverse
import CollarInj
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion homeomorph)
open ThreeStageMeridian (threeStagePrefix lowSpine coreImage)

theorem compare_removed_iff (T : LevelTree) (s : Set (BlockUnion T)) (j : Fin 3)
    (hs : compare T '' s = Subtype.val '' lowerSpine (carriedSpines T 2) j)
    (x : BlockUnion T) (y : Stage T 2) (he : compare T x = y.val) :
    x ∈ s ↔ y ∈ lowerSpine (carriedSpines T 2) j := by
  constructor
  · intro hx
    obtain ⟨z,hz,hzy⟩ := hs ▸ (show compare T x ∈ compare T '' s from ⟨x,hx,rfl⟩)
    have : z = y := Subtype.ext (hzy.trans he)
    exact this ▸ hz
  · intro hy
    obtain ⟨z,hz,hzx⟩ := hs.symm ▸ (show y.val ∈ Subtype.val '' lowerSpine (carriedSpines T 2) j from ⟨y,hy,rfl⟩)
    exact compare_injective T (hzx.trans he.symm) ▸ hz

def complementComparison (T : LevelTree) (s : Set (BlockUnion T)) (j : Fin 3)
    (hs : compare T '' s = Subtype.val '' lowerSpine (carriedSpines T 2) j) :
    C(↥(threeStagePrefix T \ s),SpineComplement (carriedSpines T 2) j) where
  toFun x := ⟨⟨compare T x.val,compare_mem_stage T x.val x.property.1⟩,
    fun hy => x.property.2 ((compare_removed_iff T s j hs x.val _ rfl).mpr hy)⟩
  continuous_toFun := ((compare_continuous T).comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _

def complementHomeomorph (T : LevelTree) (s : Set (BlockUnion T)) (j : Fin 3)
    (hs : compare T '' s = Subtype.val '' lowerSpine (carriedSpines T 2) j) :
    ↥(threeStagePrefix T \ s) ≃ₜ SpineComplement (carriedSpines T 2) j := by
  let f := complementComparison T s j hs
  have hi : IsEmbedding (compare T) := IsEmbedding.subtypeVal.comp (homeomorph T).isEmbedding
  have he1 : IsEmbedding (fun x : ↥(threeStagePrefix T \ s) =>
      (⟨compare T x.val,compare_mem_stage T x.val x.property.1⟩ : Stage T 2)) :=
    (hi.comp IsEmbedding.subtypeVal).codRestrict (stageSet T 2) _
  have he : IsEmbedding f := he1.codRestrict (lowerSpine (carriedSpines T 2) j)ᶜ _
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨d,hd⟩ := mem_iUnion.mp y.val.property
    obtain ⟨v,p,hp⟩ := mem_iUnion.mp hd
    let x := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T d.val v p
    have hxy : compare T x = y.val.val := (compare_block T d.val v p).trans hp
    have hx : x ∈ threeStagePrefix T := mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨v,p,rfl⟩⟩
    refine ⟨⟨x,hx,fun hx => y.property ((compare_removed_iff T s j hs x y.val hxy).mp hx)⟩,?_⟩
    exact Subtype.ext (Subtype.ext hxy)
  exact (Equiv.ofBijective f ⟨he.injective,hsur⟩).toHomeomorphOfIsInducing he.isInducing

theorem pi1_homeomorph_bijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : Function.Bijective (FundamentalGroup.map e.toHomotopyEquiv.toFun x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  have h : Function.Bijective (E.functor.map (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk x)) :=
    ⟨E.functor.map_injective,E.functor.map_surjective⟩
  exact CategoryTheory.End.homEquiv.symm.bijective.comp (h.comp CategoryTheory.End.homEquiv.bijective)

theorem lowSpinePi1_of_noTerminal (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) :
    (lowerSpine (carriedSpines T 2) 1)ᶜ.Nonempty ∧
    ∀ x : SpineComplement (carriedSpines T 2) 1,
      Function.Bijective (FundamentalGroup.map
        (spineInclusion (carriedSpines T 2) (j := 0) (k := 1) (by decide)) x) := by
  let e := complementHomeomorph T (lowSpine T) 1 (spine_pushforward T)
  let f := complementHomeomorph T (coreImage T 0 (rootVertex T)) 0 (rootSpine_pushforward T)
  obtain ⟨hne,hbij⟩ := ActualLowSpinePi1Proof.lowSpineComplementPi1Target_holds T hT
  constructor
  · obtain ⟨x,hx⟩ := hne
    exact ⟨(e ⟨x,hx⟩).val,(e ⟨x,hx⟩).property⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    let i := ActualLowSpinePi1Next.lowSpineRootInclusion T
    let k := spineInclusion (carriedSpines T 2) (j := 0) (k := 1) (by decide)
    have hmap : (FundamentalGroup.map k (e x)).comp (FundamentalGroup.map e.toHomotopyEquiv.toFun x) =
        (FundamentalGroup.map f.toHomotopyEquiv.toFun (i x)).comp (FundamentalGroup.map i x) := by
      ext z
      exact (Path.Homotopic.Quotient.map_comp (p := z.asHom) (f := e.toHomotopyEquiv.toFun) (g := k)).symm.trans
        (Path.Homotopic.Quotient.map_comp (p := z.asHom) (f := i) (g := f.toHomotopyEquiv.toFun))
    apply (Function.Bijective.of_comp_iff _ (pi1_homeomorph_bijective e x)).mp
    change Function.Bijective ((FundamentalGroup.map k (e x)).comp (FundamentalGroup.map e.toHomotopyEquiv.toFun x))
    rw [hmap]
    exact (pi1_homeomorph_bijective f (i x)).comp (hbij x)
end Poincare4D.Thm51Rows34
