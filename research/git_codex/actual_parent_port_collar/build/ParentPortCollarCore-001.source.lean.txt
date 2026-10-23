import ParentPositiveCylinder
import ParentPortBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualParentPortCollar
open Set Metric Topology Function ContinuousMap unitInterval
open GlobalSelfPlumbing ActualReembeddingContract ActualAttachingCoreNDR
open ActualKinkyBlockMappingCylinder CoreFramedTubeBridge
variable {n : ℕ}

theorem continuous_inwardHeight : Continuous inwardHeight := by
  apply Continuous.subtype_mk
  exact continuous_const.sub (continuous_subtype_val.div_const 2)

theorem inwardHeight_pos (t : I) : 0<(inwardHeight t:ℝ) := by
  change 0<1-(t:ℝ)/2
  linarith [t.property.2]

theorem inwardHeight_injective : Injective inwardHeight := by
  intro s t h
  have hh := congrArg Subtype.val h
  change 1-(s:ℝ)/2=1-(t:ℝ)/2 at hh
  exact Subtype.ext (by linarith)

theorem inwardHeight_zero : inwardHeight 0=1 := by
  apply Subtype.ext
  norm_num [inwardHeight]

def parentCollar (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    C(FiniteKinkPorts.OuterTorus m × I,FiniteKinkPlumbing.Space sign) :=
  (blockRay sign).comp
    ⟨fun p=>(parentBoundaryMap sign m k p.1,inwardHeight p.2),
      ((parentBoundaryMap sign m k).continuous.comp continuous_fst).prodMk
        (continuous_inwardHeight.comp continuous_snd)⟩

theorem isClosedEmbedding_parentCollar (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    IsClosedEmbedding (parentCollar sign m k) := by
  apply (parentCollar sign m k).continuous.isClosedEmbedding
  intro p q h
  have hh := blockRay_eq_of_positive sign
    (parentBoundaryMap sign m k p.1,inwardHeight p.2)
    (parentBoundaryMap sign m k q.1,inwardHeight q.2) (inwardHeight_pos q.2) h
  exact Prod.ext (parentBoundaryMap_injective sign m k (congrArg Prod.fst hh))
    (inwardHeight_injective (congrArg Prod.snd hh))

theorem parentCollar_zero (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus m) :
    parentCollar sign m k (a,0)=explicitAttachMap sign (fun _=>m) k a := by
  change blockRay sign (parentBoundaryMap sign m k a,inwardHeight 0)=_
  rw [inwardHeight_zero,blockRay_one,parentBoundaryMap_coe]

theorem parentCollar_strip_image (sign : Fin n → Bool) (m : ℕ) (k : Fin n) (s : I) :
    parentCollar sign m k '' {p | ‖(p.1.2:Plane)‖<normalRadius ∧ (p.2:ℝ)<s} =
      blockRay sign '' {q | q.1∈parentBoundaryMap sign m k '' {a | ‖(a.2:Plane)‖<normalRadius} ∧
        1-(s:ℝ)/2<(q.2:ℝ)} := by
  ext x
  constructor
  · rintro ⟨p,⟨hp,ht⟩,rfl⟩
    refine ⟨(parentBoundaryMap sign m k p.1,inwardHeight p.2),⟨⟨p.1,hp,rfl⟩,?_⟩,rfl⟩
    change 1-(s:ℝ)/2<1-(p.2:ℝ)/2
    linarith
  · rintro ⟨q,⟨⟨a,ha,haq⟩,hq⟩,rfl⟩
    let t : I := ⟨2*(1-(q.2:ℝ)),by constructor <;> linarith [q.2.property.1,q.2.property.2,s.property.2]⟩
    have ht : (t:ℝ)<s := by dsimp [t]; linarith
    have htime : inwardHeight t=q.2 := by
      apply Subtype.ext
      change 1-(2*(1-(q.2:ℝ)))/2=(q.2:ℝ)
      ring
    refine ⟨(a,t),⟨ha,ht⟩,?_⟩
    change blockRay sign (parentBoundaryMap sign m k a,inwardHeight t)=blockRay sign q
    rw [haq,htime]

theorem isOpen_parentCollar_strip (sign : Fin n → Bool) (m : ℕ) (k : Fin n) (s : I) :
    IsOpen (parentCollar sign m k '' {p | ‖(p.1.2:Plane)‖<normalRadius ∧ (p.2:ℝ)<s}) := by
  rw [parentCollar_strip_image]
  exact isOpen_blockRay_upper_image sign _ (isOpen_parentBoundary_interior sign m k)
    (1-(s:ℝ)/2) (by linarith [s.property.2])

#print axioms isClosedEmbedding_parentCollar
#print axioms isOpen_parentCollar_strip
end Poincare4D.ActualParentPortCollar
