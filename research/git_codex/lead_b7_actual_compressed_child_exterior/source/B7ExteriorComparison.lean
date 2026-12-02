import B7ExteriorSelectedHeight
import B7ExteriorVanKampen

/-! Local exterior comparison in the unchanged original branch. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower lowerSpine)
open SmoothStageLead SeamCompression B7BBranch Row4Design
open ComplementMeridians.FiniteNormalChartKernel (injective_at_other_basepoint)
open ComplementMeridians.FiniteNormalChartSurjectivity (surjective_at_other_basepoint)
open Thm51Rows34 (InternalTower)
open Thm51Rows34.R2 (BlockPin)

/-- The comparison in the actual old branch, phrased for its literal subsets. -/
def LocalNegligible {Y : Type} [TopologicalSpace Y] (A X : Set Y) : Prop :=
  ∃ h : A ⊆ X, PathConnectedSpace A ∧
    ∀ x : A, Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) x)

private def homeo_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (hf : IsEmbedding f) (E : Set X) : E ≃ₜ (f '' E) := by
  let g := fun x : E => f x.val
  have hg : IsEmbedding g := hf.comp IsEmbedding.subtypeVal
  have he : range g = f '' E := by
    ext y
    exact ⟨fun ⟨x,he⟩ => ⟨x.val,x.property,he⟩, fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩⟩
  exact hg.toHomeomorph.trans (Homeomorph.setCongr he)

private theorem image_compl {X Y : Type} {f : X → Y} (hi : Function.Injective f) (A : Set X) :
    f '' Aᶜ = range f \ f '' A := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨mem_range_self _,fun ⟨z,hz,he⟩ => hx (hi he ▸ hz)⟩
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,fun h => hx ⟨x,h,rfl⟩,rfl⟩

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)}
variable {h lam : ℝ}
local notation "R" => branchSet Q m (seamPort s)
variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)
variable (G : GeometricTower (B7A.tree Q (seamPort s)) m) {L : LevelTree} {n : ℕ}
  (J : InternalTower (B7A.tree Q (seamPort s)) m L n)
local notation "K" => lowerSpine G.spines 0

/-- Conjugate the actual old negligible inclusion through the two exterior comparisons. -/
theorem compressedChild_localNegligible (hcore : CoreAxis C h (rootCore (Q := Q) (s := s) G))
    (hJ : J.Negligible G.spines) :
    LocalNegligible (exterior C hh hhε hp hl hs (range J.into)) (R \ rootCore (Q := Q) (s := s) G) := by
  obtain ⟨hD,hConn,hgroup⟩ := hJ
  let D := range J.into
  let N := rootCore (Q := Q) (s := s) G
  let A := exterior C hh hhε hp hl hs D
  let E := imageExterior C hh hhε hp hl hs D
  let V := R \ N
  let E' := range (canonical C hh hhε hp hl hs) \ N
  let g := canonical C hh hhε hp hl hs
  have hg := isEmbedding_canonical C hh hhε hp hl hs
  let e0 : J.Outside ≃ₜ imageExterior C hh hhε hp hl hs D :=
    (homeo_image g hg Dᶜ).trans (Homeomorph.setCongr (image_compl hg.injective D))
  have he' : g '' Kᶜ = E' := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨mem_range_self _,fun hn => ?_⟩
      obtain ⟨z,hz,he⟩ := (canonical_core_iff C hh hhε hp hl hs N hcore x).1 hn
      exact hx ((B7A.into_embedding Q (seamPort s) m).injective he ▸ hz)
    · rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x,fun h => hx ((canonical_core_iff C hh hhε hp hl hs N hcore x).2 ⟨x,h,rfl⟩),rfl⟩
  let e1 := (homeo_image g hg Kᶜ).trans (Homeomorph.setCongr he')
  have hnD : N ⊆ newChild C hh hhε hp hl hs D := by
    rintro y ⟨x,hk,rfl⟩
    exact ⟨x,hD hk,canonical_fixed_on_core C hh hhε hp hl hs N hcore x ⟨x,hk,rfl⟩⟩
  have hav : A ⊆ V := fun _ hx => ⟨hx.1,fun hn => hx.2 (hnD hn)⟩
  let : PathConnectedSpace J.Outside := hConn
  let : PathConnectedSpace E := e0.pathConnectedSpace
  have htop := imageExterior_pi1 C hh hhε hp hl hs D J.boundary_meet
  let j := ContinuousMap.inclusion hav
  let i0 := ContinuousMap.inclusion (imageExterior_subset C hh hhε hp hl hs D)
  let i1 := (coreRetraction C hh hhε hp hl hs N hcore).equiv
  let r0 : C(J.Outside,A) := i0.comp e0.toHomotopyEquiv.toFun
  let r1 : C(↥Kᶜ,V) := i1.toFun.comp e1.toHomotopyEquiv.toFun
  have hsquare : j.comp r0 = r1.comp (J.outsideInclusion G.spines hD) := rfl
  have hr0 (x : J.Outside) : Function.Bijective (FundamentalGroup.map r0 x) := by
    change Function.Bijective (FundamentalGroup.map (i0.comp e0.toHomotopyEquiv.toFun) x)
    rw [pi1_map_comp e0.toHomotopyEquiv.toFun i0 x]
    exact (htop.2 (e0 x)).comp (equiv_pi1 e0.toHomotopyEquiv x)
  have hr1 (x : ↥Kᶜ) : Function.Bijective (FundamentalGroup.map r1 x) := by
    change Function.Bijective (FundamentalGroup.map (i1.toFun.comp e1.toHomotopyEquiv.toFun) x)
    rw [pi1_map_comp]
    exact (equiv_pi1 i1 (e1 x)).comp (equiv_pi1 e1.toHomotopyEquiv x)
  let x : J.Outside := Classical.choice inferInstance
  have htotal : Function.Bijective (FundamentalGroup.map (j.comp r0) x) := by
    rw [hsquare, pi1_map_comp]
    exact (hr1 _).comp (hgroup x)
  rw [pi1_map_comp] at htotal
  have hj : Function.Bijective (FundamentalGroup.map j (r0 x)) := by
    constructor
    · intro a b hab
      obtain ⟨p,rfl⟩ := (hr0 x).surjective a
      obtain ⟨q,rfl⟩ := (hr0 x).surjective b
      exact congrArg (FundamentalGroup.map r0 x) (htotal.injective hab)
    · intro y
      obtain ⟨z,hz⟩ := htotal.surjective y
      exact ⟨FundamentalGroup.map r0 x z,hz⟩
  let : PathConnectedSpace A := htop.1
  exact ⟨hav,htop.1,fun y =>
    ⟨injective_at_other_basepoint j (PathConnectedSpace.somePath (r0 x) y) hj.injective,
      surjective_at_other_basepoint j (PathConnectedSpace.somePath (r0 x) y) hj.surjective⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The comparison for the accepted adjusted child's own protected cutoff and original reembedding. -/
theorem adjustedChild_localNegligible {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
    {B : StageBase Q 3} {s : SeamIndex Q 3} {a : PortIndex Q 0}
    (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (theorem42Branches G pin a).tower 2)
    (agree : J.AgreesUpTo 1 (Nat.le_succ 1) (Nat.le_succ 1))
    (lam : ℝ) (hp : 0 < lam) (hl : lam < 1)
    (hJ : J.into.Negligible (theorem42Branches G pin a).tower.spines) :
    LocalNegligible
      (branchSet Q 2 a \ range (adjustChild G pin C hs ha J agree lam hp hl).map)
      (branchSet Q 2 a \ B7A.into Q a 2 '' lowerSpine (theorem42Branches G pin a).tower.spines 0) := by
  subst a
  let F := adjustChild G pin C hs rfl J agree lam hp hl
  have he : newChild C F.height_pos F.height_lt hp hl hs (range J.into.into) = range F.map := by
    change canonical C F.height_pos F.height_lt hp hl hs '' range J.into.into =
      range ((canonical C F.height_pos F.height_lt hp hl hs).comp J.into.into)
    exact (range_comp _ _).symm
  have h := compressedChild_localNegligible C F.height_pos F.height_lt hp hl hs
    (theorem42Branches G pin (seamPort s)).tower J.into
    (adjustedChild_coreAxis G pin C hs J agree lam hp hl) hJ
  exact (congrArg (fun Y : Set ↥(Stage Q 3) => LocalNegligible
    (branchSet Q 2 (seamPort s) \ Y)
    (branchSet Q 2 (seamPort s) \ rootCore (s := s) (theorem42Branches G pin (seamPort s)).tower)) he).mp h

set_option backward.isDefEq.respectTransparency false in
/-- At every original port, the comparison concerns the literal child map of the accepted placement. -/
theorem theorem42_child_localNegligible (h41 : theorem41Strong) {Q : LevelTree}
    (G : GeometricTower Q 3) (pin : BlockPin G) (a : PortIndex Q 0) :
    LocalNegligible
      (branchSet Q 2 a \ range (B7Theorem42Actual.childMap h41 G pin (B7Theorem42Actual.certifiedCollars Q) a))
      (branchSet Q 2 a \ B7A.into Q a 2 '' lowerSpine (theorem42Branches G pin a).tower.spines 0) := by
  let D := theorem42ChildReembeddings h41 G pin
  let C := (B7Theorem42Actual.certifiedCollars Q).seam (theorem42RootSeam Q a)
  exact adjustedChild_localNegligible G pin C rfl (seamPort_theorem42RootSeam Q a)
    (D.J a) (D.agrees a) (B7Theorem42Actual.half Q a) (B7Theorem42Actual.half_pos Q a)
    (B7Theorem42Actual.half_lt_one Q a) (D.negligible a)

end Poincare4D.B7Exterior
