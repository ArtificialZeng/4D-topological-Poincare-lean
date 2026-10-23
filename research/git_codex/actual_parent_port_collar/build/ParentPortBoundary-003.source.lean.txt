import ParentPortCollarTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualParentPortCollar
open Set Metric Topology Function ContinuousMap unitInterval
open GlobalSelfPlumbing ActualReembeddingContract ActualAttachingCoreNDR
open ActualStageSpineRelativeCollapse CoreFramedTubeBridge
variable {n : ℕ}

def parentBoundaryMap (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    C(FiniteKinkPorts.OuterTorus m,PositiveBoundary sign) :=
  (originalPositiveTube sign k).comp
    (FiniteOuterCoordinates.torusCoordinates m (ExplicitFiniteGeneratorTubes.radius sign k)
      (ExplicitFiniteGeneratorTubes.radius_pos sign k))

theorem parentBoundaryMap_coe (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus m) :
    (parentBoundaryMap sign m k a).val=explicitAttachMap sign (fun _=>m) k a := rfl

theorem parentBoundaryMap_injective (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    Injective (parentBoundaryMap sign m k) :=
  fun _ _ h=>(isClosedEmbedding_explicitAttachMap sign (fun _=>m) k).injective
    (congrArg Subtype.val h)

/-- The literal normal scaling preserves EXACTLY the strict original disk interior. -/
theorem torus_normal_strict_iff (m : ℕ) (δ : ℝ) (hδ : 0<δ)
    (a : FiniteKinkPorts.OuterTorus m) :
    ‖((FiniteOuterCoordinates.torusCoordinates m δ hδ a).2:Plane)‖<δ ↔
      ‖(a.2:Plane)‖<normalRadius := by
  have hn : 0<normalRadius := by norm_num [normalRadius]
  change ‖(δ/normalRadius) • (a.2:Plane)‖<δ ↔ ‖(a.2:Plane)‖<normalRadius
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hδ hn)]
  calc
    (δ/normalRadius)*‖(a.2:Plane)‖<δ ↔
      (δ/normalRadius)*‖(a.2:Plane)‖<(δ/normalRadius)*normalRadius := by
        rw [div_mul_cancel₀ δ hn.ne']
    _ ↔ _ := mul_lt_mul_iff_of_pos_left (div_pos hδ hn)

/-- Openness is only for strict normal interior; the entire closed tube is
retained as the domain of parentBoundaryMap. -/
theorem isOpen_parentBoundary_interior (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    IsOpen (parentBoundaryMap sign m k '' {a | ‖(a.2:Plane)‖<normalRadius}) := by
  obtain ⟨R,hR,hs⟩ := exists_original_larger_radius sign k
  let δ := ExplicitFiniteGeneratorTubes.radius sign k
  let hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  let T := FiniteOuterCoordinates.torusCoordinates m δ hδ
  let e := widePositiveChart sign k R hs
  have him : parentBoundaryMap sign m k '' {a | ‖(a.2:Plane)‖<normalRadius} =
      e '' {p : TubeCoordinates R | ‖(p.2:Plane)‖<δ} := by
    ext b
    constructor
    · rintro ⟨a,ha,rfl⟩
      have hnorm : ‖((T a).2:Plane)‖<δ := (torus_normal_strict_iff m δ hδ a).mpr ha
      let p : TubeCoordinates R := ((T a).1,⟨(T a).2,mem_ball_zero_iff.mpr (hnorm.trans hR)⟩)
      refine ⟨p,hnorm,?_⟩
      apply Subtype.ext
      exact widePositiveChart_restrict sign k R hs hR (T a).1 (T a).2
    · rintro ⟨p,hp,rfl⟩
      let q : ExplicitFiniteGeneratorTubes.SolidTorus sign k :=
        (p.1,⟨p.2,mem_closedBall_zero_iff.mpr hp.le⟩)
      let a := T.symm q
      have hTa : T a=q := T.apply_symm_apply q
      have ha : ‖(a.2:Plane)‖<normalRadius :=
        (torus_normal_strict_iff m δ hδ a).mp (by change ‖((T a).2:Plane)‖<δ; rw [hTa]; exact hp)
      refine ⟨a,ha,?_⟩
      change originalPositiveTube sign k (T a)=e p
      rw [hTa]
      apply Subtype.ext
      exact (widePositiveChart_restrict sign k R hs hR q.1 q.2).symm
  rw [him]
  exact (isOpenEmbedding_widePositiveChart sign k R hs).isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd |>.norm) continuous_const)

#print axioms isOpen_parentBoundary_interior
end Poincare4D.ActualParentPortCollar
