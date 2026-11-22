import I4XDrilling
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import DifferentialGeometry.Topology.VanKampen.Based

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open DifferentialGeometry.Topology.VanKampen

theorem homotopy_reflected_of_pi1_injective {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x y : X} (p q : Path x y)
    (hinj : Injective (FundamentalGroup.map f x))
    (hpq : Path.Homotopic (p.map f.continuous) (q.map f.continuous)) :
    Path.Homotopic p q := by
  let F := FundamentalGroupoid.map f
  let u : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk p
  let v : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk q
  let r : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk q.symm
  have he : F.map u = F.map v := Quotient.sound hpq
  have hloops : FundamentalGroup.map f x (FundamentalGroup.fromArrow (u ≫ r)) =
      FundamentalGroup.map f x (FundamentalGroup.fromArrow (v ≫ r)) := by
    change FundamentalGroup.fromArrow (F.map (u ≫ r)) =
      FundamentalGroup.fromArrow (F.map (v ≫ r))
    rw [F.map_comp, F.map_comp, he]
  have huv : u ≫ r = v ≫ r :=
    congrArg FundamentalGroup.toArrow (hinj hloops)
  exact Quotient.exact ((cancel_mono r).mp huv)

/-- Transport the same induced map between loop basepoints along a path.
This is the conjugation argument in the library's CellAttachmentFundamentalGroup. -/
private theorem pi1_bijective_at_of_path {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x x₀ : X} (p : Path x x₀)
    (h₀ : Bijective (FundamentalGroup.map f x₀)) :
    Bijective (FundamentalGroup.map f x) := by
  let eX := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let eY := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
  have hcomm (g : FundamentalGroup X x) :
      eY (FundamentalGroup.map f x g) = FundamentalGroup.map f x₀ (eX g) := by
    let F := FundamentalGroupoid.map f
    let α := (Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
      (FundamentalGroupoid.mk x₀)).symm ⟦p⟧
    change (F.mapIso α).conj (F.mapEnd _ g) = F.mapEnd _ (α.conj g)
    apply End.ext
    exact (F.map_conj α g).symm
  have heq : (FundamentalGroup.map f x : FundamentalGroup X x → FundamentalGroup Y (f x)) =
      eY.symm ∘ (FundamentalGroup.map f x₀ :
        FundamentalGroup X x₀ → FundamentalGroup Y (f x₀)) ∘ eX := by
    funext g
    apply eY.injective
    simpa only [Function.comp_apply, MulEquiv.apply_symm_apply] using hcomm g
  rw [heq]
  exact eY.symm.bijective.comp (h₀.comp eX.bijective)

theorem pi1_open_left_inclusion_of_right_iso {X : Type} [TopologicalSpace X]
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ)
    (x₀ : X) (h₀ : x₀ ∈ A ∩ B) [PathConnectedSpace A] [PathConnectedSpace B]
    [PathConnectedSpace (↑(A ∩ B))]
    (hiso : Bijective (fundamentalGroupInterToRight A B x₀ h₀)) (a : A) :
    Bijective (FundamentalGroup.map (singularSubspaceInclusion A) a) := by
  let g := fundamentalGroupInterToRight A B x₀ h₀
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).mpr hiso
  have hpush := fundamentalGroup_isPushout A B hA hB hcover x₀ h₀
  let : IsIso (fundamentalGroupLeftToAmbient A x₀ h₀.1) := hpush.isIso_inl_of_isIso
  let j := fundamentalGroupLeftToAmbient A x₀ h₀.1
  have hbij : Bijective j := (ConcreteCategory.isIso_iff_bijective j).mp inferInstance
  have he : (j : FundamentalGroup A ⟨x₀, h₀.1⟩ → FundamentalGroup X x₀) =
      FundamentalGroup.map (singularSubspaceInclusion A) ⟨x₀, h₀.1⟩ := by
    funext p
    change FundamentalGroup.mapOfEq (subsetToAmbient A) (leftBasepoint_toAmbient A x₀ h₀.1) p = _
    exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map (subsetToAmbient A)
      ⟨x₀, h₀.1⟩ x₀ (leftBasepoint_toAmbient A x₀ h₀.1) p)
  rw [he] at hbij
  exact pi1_bijective_at_of_path (singularSubspaceInclusion A)
    (PathConnectedSpace.somePath a ⟨x₀, h₀.1⟩) hbij

/-- The two open parts of an interior tube cut. The left set is the old tail
minus the thinner closed tube, and the right set is the larger open tube.
Radial clamping supplies the retraction of the left set onto the drilled tail. -/
structure DrillingOpenCover {Z : Type} [TopologicalSpace Z] (Y X : Set Z) (hYX : Y ⊆ X) where
  left : Set X
  right : Set X
  left_open : IsOpen left
  right_open : IsOpen right
  cover : left ∪ right = univ
  point : X
  point_mem : point ∈ left ∩ right
  left_connected : PathConnectedSpace left
  right_connected : PathConnectedSpace right
  overlap_connected : PathConnectedSpace (↑(left ∩ right))
  overlap_right_iso : Bijective (fundamentalGroupInterToRight left right point point_mem)
  left_mem : ∀ y : Y, inc Y X hYX y ∈ left
  retreat : C(left, Y)
  retreat_fixed : ∀ y : Y, retreat ⟨inc Y X hYX y, left_mem y⟩ = y

theorem drillingCover_joined {Z : Type} [TopologicalSpace Z]
    {Y X : Set Z} {hYX : Y ⊆ X} (D : DrillingOpenCover Y X hYX) (y z : Y) :
    Joined y z := by
  have := D.left_connected
  have h := (PathConnectedSpace.joined
    (⟨inc Y X hYX y, D.left_mem y⟩ : D.left) ⟨inc Y X hYX z, D.left_mem z⟩).map D.retreat.continuous
  exact (D.retreat_fixed y) ▸ (D.retreat_fixed z) ▸ h

theorem drillingCover_reflectsPathHomotopy {Z : Type} [TopologicalSpace Z]
    {Y X : Set Z} {hYX : Y ⊆ X} (D : DrillingOpenCover Y X hYX) :
    ReflectsPathHomotopy hYX := by
  have := D.left_connected
  have := D.right_connected
  have := D.overlap_connected
  let j := inc Y X hYX
  let i : C(Y, D.left) := ⟨fun y => ⟨j y, D.left_mem y⟩, j.continuous.subtype_mk _⟩
  let k := singularSubspaceInclusion D.left
  intro x y p q h
  let pL := p.map i.continuous
  let qL := q.map i.continuous
  have hqj : qL.map k.continuous = q.map j.continuous := by ext; rfl
  have hpj : pL.map k.continuous = p.map j.continuous := by ext; rfl
  have hW : Path.Homotopic (pL.map k.continuous) (qL.map k.continuous) := by rwa [hpj, hqj]
  have hinj := (pi1_open_left_inclusion_of_right_iso D.left D.right
    D.left_open D.right_open D.cover D.point D.point_mem D.overlap_right_iso (i x)).1
  have hL := homotopy_reflected_of_pi1_injective k pL qL hinj hW
  have hx : D.retreat (i x) = x := D.retreat_fixed x
  have hy : D.retreat (i y) = y := D.retreat_fixed y
  have backed := (hL.map D.retreat).pathCast hx.symm hy.symm
  have hp : (pL.map D.retreat.continuous).cast hx.symm hy.symm = p := by
    ext t
    exact congrArg Subtype.val (D.retreat_fixed (p t))
  have hq : (qL.map D.retreat.continuous).cast hx.symm hy.symm = q := by
    ext t
    exact congrArg Subtype.val (D.retreat_fixed (q t))
  rwa [hp, hq] at backed

variable {P : Type} [TopologicalSpace P] {U : Opens P}

theorem interiorDrilling_of_cover {X Y K : Set (W U)} (hYX : Y ⊆ X)
    (hout : Y \ K = X \ K) (hK : IsCompact K) (hKi : K ⊆ interior X)
    (hKside : K ⊆ interiorStratum U) (D : DrillingOpenCover Y X hYX) :
    InteriorDrilling X Y K :=
  ⟨hYX, hout, hK, hKi, hKside, fun y z _ => drillingCover_joined D y z,
    drillingCover_reflectsPathHomotopy D⟩

end Poincare4D.H1.Handle.I4X
