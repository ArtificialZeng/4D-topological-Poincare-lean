import Poincare4D.FiniteKinkCoreRange
import Poincare4D.PuncturedNormalWinding

/-! Actual zero-kink calibration for the meridian calculation in Freedman
Lemma 4.1. The space and core are the existing signed-plumbing quotient and
its existing pasted core map. This is not the three-stage complement theorem
or a faithful smooth tower/reembedding specification. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Reembedding44.ZeroKinkCoreComplement
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius)
open FramingInvariant

abbrev zeroSign : Fin 0 → Bool := Fin.elim0
abbrev BaseDisk := FiniteKinkCore.SourceDisk 0
abbrev NormalDisk := closedBall (0 : Plane) normalRadius
abbrev Complement := (range (FiniteKinkCore.coreDisk zeroSign))ᶜ

private theorem outsideBase_zero : FiniteKinkPorts.outsideBase 0 =
    closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 0) := by
  ext z
  simp [FiniteKinkPorts.outsideBase, FiniteKinkPorts.Label]

private def outsideCoordinates : FiniteKinkPorts.Outside 0 ≃ₜ BaseDisk × NormalDisk where
  toFun p := (⟨p.1.val,by
    change p.1.val ∈ closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 0)
    rw [← outsideBase_zero]
    exact p.1.property⟩,p.2)
  invFun p := (⟨p.1.val,by
    change p.1.val ∈ FiniteKinkPorts.outsideBase 0
    rw [outsideBase_zero]
    exact p.1.property⟩,p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_fst
    · exact continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_fst
    · exact continuous_snd

private theorem outside_surjective : Surjective (FiniteKinkPlumbing.outsideInclusion zeroSign) := by
  intro x
  have hx : x ∈ range (FiniteKinkPlumbing.localsInclusion zeroSign) ∪
      range (FiniteKinkPlumbing.outsideInclusion zeroSign) := by
    rw [FiniteKinkPlumbing.inclusions_cover]
    exact mem_univ x
  rcases hx with ⟨⟨k,p⟩,_⟩ | hx
  · exact Fin.elim0 k
  · exact hx

private def outsideHomeomorph : FiniteKinkPorts.Outside 0 ≃ₜ FiniteKinkPlumbing.Space zeroSign :=
  (Equiv.ofBijective (FiniteKinkPlumbing.outsideInclusion zeroSign)
    ⟨(FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion zeroSign).injective,
      outside_surjective⟩).toHomeomorphOfContinuousClosed
      (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion zeroSign).continuous
      (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion zeroSign).isClosedMap

/-- The whole actual zero-kink quotient is the ordinary disk bundle. -/
def wholeCoordinates : FiniteKinkPlumbing.Space zeroSign ≃ₜ BaseDisk × NormalDisk :=
  outsideHomeomorph.symm.trans outsideCoordinates

private theorem wholeCoordinates_outside (p : FiniteKinkPorts.Outside 0) :
    wholeCoordinates (FiniteKinkPlumbing.outsideInclusion zeroSign p) = outsideCoordinates p := by
  change outsideCoordinates (outsideHomeomorph.symm (outsideHomeomorph p)) = _
  rw [Homeomorph.symm_apply_apply]

private theorem outsideCoordinates_snd (p : FiniteKinkPorts.Outside 0) :
    (outsideCoordinates p).2 = p.2 := rfl

/-- The exact deleted core is the zero normal section, including its edge. -/
theorem mem_core_iff (x : FiniteKinkPlumbing.Space zeroSign) :
    x ∈ range (FiniteKinkCore.coreDisk zeroSign) ↔
      ((wholeCoordinates x).2 : Plane) = 0 := by
  obtain ⟨p,rfl⟩ := outside_surjective x
  rw [FiniteKinkRetraction.range_coreDisk, FiniteKinkRetraction.coreSet,
    wholeCoordinates_outside]
  constructor
  · rintro (⟨q,hq,hqp⟩ | ⟨⟨k,q⟩,_,_⟩)
    · have he := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion zeroSign).injective hqp
      subst q
      rw [outsideCoordinates_snd]
      exact hq
    · exact Fin.elim0 k
  · intro hp
    rw [outsideCoordinates_snd] at hp
    exact Or.inl ⟨p,hp,rfl⟩

/-- Deleting the ACTUAL core gives disk times punctured closed normal disk. -/
def complementCoordinates : Complement ≃ₜ BaseDisk × PuncturedDisk normalRadius where
  toFun x := ((wholeCoordinates x.val).1,
    ⟨(wholeCoordinates x.val).2, fun h => x.property ((mem_core_iff x.val).mpr h)⟩)
  invFun p := ⟨wholeCoordinates.symm (p.1,p.2.val),by
    intro hx
    have hh := (mem_core_iff _).mp hx
    rw [Homeomorph.apply_symm_apply] at hh
    exact p.2.property hh⟩
  left_inv x := by
    apply Subtype.ext
    exact wholeCoordinates.symm_apply_apply x.val
  right_inv p := by
    apply Prod.ext
    · change (wholeCoordinates (wholeCoordinates.symm (p.1,p.2.val))).1 = p.1
      exact congrArg Prod.fst (wholeCoordinates.apply_symm_apply (p.1,p.2.val))
    · apply Subtype.ext
      change (wholeCoordinates (wholeCoordinates.symm (p.1,p.2.val))).2 = p.2.val
      exact congrArg Prod.snd (wholeCoordinates.apply_symm_apply (p.1,p.2.val))
  continuous_toFun :=
    ((wholeCoordinates.continuous.comp continuous_subtype_val).fst).prodMk
      (((wholeCoordinates.continuous.comp continuous_subtype_val).snd).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact wholeCoordinates.symm.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- Exact polar coordinates on this actual complement, rather than an
abstract space with the same homology. -/
def polarCoordinates : Complement ≃ₜ
    BaseDisk × (Ioc (0 : ℝ) normalRadius × Circle) :=
  complementCoordinates.trans
    ((Homeomorph.refl BaseDisk).prodCongr (FramingInvariant.polarCoordinates normalRadius))

private def baseZero : BaseDisk :=
  ⟨0,by simp [(FiniteKinkPorts.outerRadius_pos 0).le]⟩

def meridianInclusion : C(PuncturedDisk normalRadius,Complement) :=
  ⟨fun w => complementCoordinates.symm (baseZero,w),
    complementCoordinates.symm.continuous.comp (continuous_const.prodMk continuous_id)⟩

def normalRead : C(Complement,PuncturedDisk normalRadius) :=
  ⟨fun x => (complementCoordinates x).2,continuous_snd.comp complementCoordinates.continuous⟩

private def positiveNormal : PuncturedDisk normalRadius :=
  positivePoint normalRadius (normalRadius/2) (by norm_num [normalRadius])
    (by norm_num [normalRadius])

/-- The actual normal meridians are based at one point of the actual
complement. Every integer parameter describes the real complex rotation. -/
def meridian (m : ℤ) : Path (meridianInclusion positiveNormal) (meridianInclusion positiveNormal) :=
  (normalRotationLoop normalRadius m positiveNormal).map meridianInclusion.continuous

private theorem read_base : normalRead (meridianInclusion positiveNormal) = positiveNormal := by
  exact congrArg Prod.snd (complementCoordinates.apply_symm_apply (baseZero,positiveNormal))

private theorem read_meridian (m : ℤ) :
    ((meridian m).map normalRead.continuous).cast read_base.symm read_base.symm =
      normalRotationLoop normalRadius m positiveNormal := by
  apply Path.ext
  funext t
  change (complementCoordinates (complementCoordinates.symm _)).2 = _
  rw [Homeomorph.apply_symm_apply]

private theorem winding_cast {r : ℝ} {w w' : PuncturedDisk r} (p : Path w w) (h : w = w') :
    normalWinding (p.cast h.symm h.symm) = normalWinding p := by
  subst w'
  rfl

theorem winding_meridian (m : ℤ) :
    normalWinding ((meridian m).map normalRead.continuous) = m := by
  rw [← winding_cast _ read_base, read_meridian]
  exact normalWinding_rotation normalRadius (normalRadius/2)
    (by norm_num [normalRadius]) (by norm_num [normalRadius]) m

/-- These actual complement meridians cannot become equal by a based
homotopy unless their integer winding parameters agree. -/
theorem meridian_homotopic_iff (m k : ℤ) : (meridian m).Homotopic (meridian k) ↔ m = k := by
  constructor
  · intro h
    have hh := normalWinding_homotopic (h.map normalRead)
    rwa [winding_meridian,winding_meridian] at hh
  · rintro rfl
    exact Path.Homotopic.refl _

end Poincare4D.Reembedding44.ZeroKinkCoreComplement
