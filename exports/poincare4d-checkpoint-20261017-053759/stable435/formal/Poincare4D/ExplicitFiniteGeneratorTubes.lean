import Poincare4D.FiniteTubeBoundaryInterior
import Poincare4D.ExplicitProtectedTube

/-! Literal actual periodic product tubes transported through the existing
common open quotient coordinates. Only the radii are selected; all complete
Re/Im transverse coordinate formulas remain part of the contract. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ExplicitFiniteGeneratorTubes
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkGeneratorTubes
open TwoKinkGeneratorTubes (gamma_core_mem_corridor)
variable {n:ℕ}

theorem exists_radius_in_common (sign : Fin n→Bool) (k : Fin n) :
    ∃δ : ℝ,0<δ ∧ δ<ExplicitProtectedTube.radius (sign k) ∧
      ∀z : loopCircle,∀x : closedBall (0:Plane) (ExplicitProtectedTube.radius (sign k)),
        ‖(x:Plane)‖≤δ→
        (⟨k,(ExplicitProtectedTube.tube (sign k) (z,x):Space (sign k))⟩:Σ j,Space (sign j))∈range (oldMap sign) := by
  let F : C(ExplicitProtectedTube.SolidTorus (sign k),Σ j,Space (sign j)) :=
    ⟨fun p=>⟨k,(ExplicitProtectedTube.tube (sign k) p:Space (sign k))⟩,
      continuous_sigmaMk.comp (continuous_subtype_val.comp (ExplicitProtectedTube.tube (sign k)).continuous)⟩
  let V : Set (ExplicitProtectedTube.SolidTorus (sign k)) := F ⁻¹' range (oldMap sign)
  have hV : IsOpen V := (isOpenEmbedding_oldMap sign).isOpen_range.preimage F.continuous
  have hc : (univ×ˢ{ExplicitProtectedTube.center (sign k)})⊆V := by
    rintro ⟨z,x⟩ ⟨_,hx⟩
    rcases mem_singleton_iff.mp hx with rfl
    change (⟨k,(ExplicitProtectedTube.tube (sign k) (z,ExplicitProtectedTube.center (sign k)):Space (sign k))⟩:Σ j,Space (sign j))∈range (oldMap sign)
    rw [ExplicitProtectedTube.tube_center]
    exact core_mem_oldMap sign k z
  obtain ⟨A,B,_,hB,hA,hzero,hAB⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hV hc
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hB (ExplicitProtectedTube.center (sign k)) (hzero (mem_singleton _))
  let δ := min (ExplicitProtectedTube.radius (sign k)/2) (ε/2)
  refine ⟨δ,lt_min (half_pos (ExplicitProtectedTube.radius_pos (sign k))) (half_pos hε),
    (min_le_left _ _).trans_lt (half_lt_self (ExplicitProtectedTube.radius_pos (sign k))),?_⟩
  intro z x hx
  apply hAB
  refine ⟨hA (mem_univ z),hball ?_⟩
  change dist (x:Plane) 0<ε
  rw [dist_zero_right]
  exact hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))

def radius (sign : Fin n→Bool) (k : Fin n) : ℝ := (exists_radius_in_common sign k).choose

theorem radius_pos (sign : Fin n→Bool) (k : Fin n) : 0<radius sign k :=
  (exists_radius_in_common sign k).choose_spec.1

theorem radius_lt (sign : Fin n→Bool) (k : Fin n) : radius sign k<ExplicitProtectedTube.radius (sign k) :=
  (exists_radius_in_common sign k).choose_spec.2.1

abbrev SolidTorus (sign : Fin n→Bool) (k : Fin n) := loopCircle×closedBall (0:Plane) (radius sign k)

def center (sign : Fin n→Bool) (k : Fin n) : closedBall (0:Plane) (radius sign k) :=
  ⟨0,by simp [(radius_pos sign k).le]⟩

def diskInclusion (sign : Fin n→Bool) (k : Fin n) : closedBall (0:Plane) (radius sign k)→
    closedBall (0:Plane) (ExplicitProtectedTube.radius (sign k)) :=
  Set.inclusion (closedBall_subset_closedBall (radius_lt sign k).le)

def oldTube (sign : Fin n→Bool) (k : Fin n) : C(SolidTorus sign k,Σ j,Space (sign j)) :=
  ⟨fun p=>⟨k,(ExplicitProtectedTube.tube (sign k) (p.1,diskInclusion sign k p.2):Space (sign k))⟩,
    continuous_sigmaMk.comp (continuous_subtype_val.comp
      ((ExplicitProtectedTube.tube (sign k)).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.subtype_mk _ |>.comp continuous_snd))))⟩

theorem injective_oldTube (sign : Fin n→Bool) (k : Fin n) : Injective (oldTube sign k) := by
  intro p q h
  have he : ExplicitProtectedTube.tube (sign k) (p.1,diskInclusion sign k p.2)=
      ExplicitProtectedTube.tube (sign k) (q.1,diskInclusion sign k q.2) :=
    Subtype.ext (eq_of_heq (Sigma.mk.inj h).2)
  have hpq := (ExplicitProtectedTube.isClosedEmbedding_tube (sign k)).injective he
  have hp1 : p.1=q.1 := congrArg (fun a : ExplicitProtectedTube.SolidTorus (sign k)=>a.1) hpq
  have hp2 : (p.2:Plane)=(q.2:Plane) := congrArg (fun a : ExplicitProtectedTube.SolidTorus (sign k)=>(a.2:Plane)) hpq
  exact Prod.ext hp1 (Subtype.ext hp2)

theorem oldTube_mem_common (sign : Fin n→Bool) (k : Fin n) (p : SolidTorus sign k) :
    oldTube sign k p∈range (oldMap sign) :=
  (exists_radius_in_common sign k).choose_spec.2.2 p.1 (diskInclusion sign k p.2)
    (mem_closedBall_zero_iff.mp p.2.2)

def oldRangeHomeomorph (sign : Fin n→Bool) : CommonSpace sign≃ₜrange (oldMap sign) :=
  (isOpenEmbedding_oldMap sign).isEmbedding.toHomeomorph

def coordinateLift (sign : Fin n→Bool) (k : Fin n) : C(SolidTorus sign k,CommonSpace sign) :=
  ⟨fun p=>(oldRangeHomeomorph sign).symm ⟨oldTube sign k p,oldTube_mem_common sign k p⟩,
    (oldRangeHomeomorph sign).symm.continuous.comp ((oldTube sign k).continuous.subtype_mk _)⟩

theorem coordinateLift_spec (sign : Fin n→Bool) (k : Fin n) (p : SolidTorus sign k) :
    oldMap sign (coordinateLift sign k p)=oldTube sign k p :=
  congrArg Subtype.val ((oldRangeHomeomorph sign).apply_symm_apply _)

def tube (sign : Fin n→Bool) (k : Fin n) : C(SolidTorus sign k,FiniteKinkPlumbing.Space sign) :=
  ⟨actualMap sign∘coordinateLift sign k,(isOpenEmbedding_actualMap sign).continuous.comp (coordinateLift sign k).continuous⟩

theorem isClosedEmbedding_tube (sign : Fin n→Bool) (k : Fin n) : IsClosedEmbedding (tube sign k) := by
  apply (tube sign k).continuous.isClosedEmbedding
  intro p q h
  apply injective_oldTube sign k
  rw [←coordinateLift_spec,←coordinateLift_spec]
  exact congrArg (oldMap sign) ((isOpenEmbedding_actualMap sign).injective h)

theorem disjoint_tubes (sign : Fin n→Bool) :
    Pairwise (fun k j=>Disjoint (range (tube sign k)) (range (tube sign j))) := by
  intro k j hkj
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,h⟩
  have he := congrArg (oldMap sign) ((isOpenEmbedding_actualMap sign).injective h)
  rw [coordinateLift_spec,coordinateLift_spec] at he
  exact hkj (congrArg Sigma.fst he).symm

def coreCircle (sign : Fin n→Bool) (k : Fin n) : C(loopCircle,FiniteKinkPlumbing.Space sign) :=
  (tube sign k).comp ⟨fun z=>(z,center sign k),continuous_id.prodMk continuous_const⟩

theorem coreCircle_oldCoordinates (sign : Fin n→Bool) (k : Fin n) (z : loopCircle) :
    oldMap sign (coordinateLift sign k (z,center sign k))=
      ⟨k,(BoundaryPeriodicFamily.coreCircle (sign k) z:Space (sign k))⟩ := by
  rw [coordinateLift_spec]
  change (⟨k,(ExplicitProtectedTube.tube (sign k)
    (z,ExplicitProtectedTube.center (sign k)):Space (sign k))⟩:Σ j,Space (sign j))=_
  rw [ExplicitProtectedTube.tube_center]

theorem injective_coreCircle (sign : Fin n→Bool) (k : Fin n) : Injective (coreCircle sign k) := by
  intro z w h
  exact congrArg Prod.fst ((isClosedEmbedding_tube sign k).injective h)

theorem radius_lt_width (sign : Fin n→Bool) (k : Fin n) :
    radius sign k<BoundaryPeriodicFamily.width :=
  (radius_lt sign k).trans (ExplicitProtectedTube.radius_lt_width (sign k))

def transverseCoordinates (sign : Fin n→Bool) (k : Fin n)
    (w : closedBall (0:Plane) (radius sign k)) : BoundaryPeriodicFamily.Transverse :=
  ExplicitPeriodicTube.transverseCoordinates (radius_lt_width sign k) w

theorem transverseCoordinates_re (sign : Fin n→Bool) (k : Fin n)
    (w : closedBall (0:Plane) (radius sign k)) :
    ((transverseCoordinates sign k w).1:ℝ)=(w:Plane).re := rfl

theorem transverseCoordinates_im (sign : Fin n→Bool) (k : Fin n)
    (w : closedBall (0:Plane) (radius sign k)) :
    (transverseCoordinates sign k w).2=(w:Plane).im := rfl

/-- This is the whole closed-disk parameter formula, including its edge. -/
theorem oldTube_apply (sign : Fin n→Bool) (k : Fin n) (p : SolidTorus sign k) :
    oldTube sign k p=⟨k,(BoundaryPeriodicFamily.periodicFamily (sign k)
      (p.1,transverseCoordinates sign k p.2):Space (sign k))⟩ := rfl

theorem coordinateLift_periodicFamily (sign : Fin n→Bool) (k : Fin n) (p : SolidTorus sign k) :
    oldMap sign (coordinateLift sign k p)=⟨k,(BoundaryPeriodicFamily.periodicFamily (sign k)
      (p.1,transverseCoordinates sign k p.2):Space (sign k))⟩ := by
  rw [coordinateLift_spec,oldTube_apply]

/-- Spelled out real and imaginary coordinates on the entire closed disk. -/
theorem coordinateLift_re_im (sign : Fin n→Bool) (k : Fin n) (z : loopCircle)
    (w : closedBall (0:Plane) (radius sign k)) :
    oldMap sign (coordinateLift sign k (z,w))=
      ⟨k,(BoundaryPeriodicFamily.periodicFamily (sign k)
        (z,(⟨(w:Plane).re,ExplicitPeriodicTube.re_mem_width (radius_lt_width sign k) w⟩,
          (w:Plane).im)):Space (sign k))⟩ :=
  coordinateLift_periodicFamily sign k (z,w)

/-- The center agrees with the already constructed actual generator, without
identifying either full tube with a previously chosen map. -/
theorem coreCircle_eq_original (sign : Fin n→Bool) (k : Fin n) :
    coreCircle sign k=FiniteKinkGeneratorTubes.coreCircle sign k := by
  ext z
  change actualMap sign (coordinateLift sign k (z,center sign k))=
    actualMap sign (FiniteKinkGeneratorTubes.coordinateLift sign k
      (z,FiniteKinkGeneratorTubes.center sign k))
  apply congrArg (actualMap sign)
  apply (isOpenEmbedding_oldMap sign).injective
  rw [coreCircle_oldCoordinates,FiniteKinkGeneratorTubes.coreCircle_oldCoordinates]

end Poincare4D.ExplicitFiniteGeneratorTubes
