import ReverseClaspLocalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ReverseClasp
open Set Metric Topology ContinuousMap
open IndependentSignedClasp ClaspSpanning ClaspHomology DifferentialGeometry.Topology

abbrev NormalRadii := Ioc (0:ℝ) (1/100:ℝ)
def meridianRadius : NormalRadii := ⟨1/200,by norm_num⟩
instance normalRadii_contractible : ContractibleSpace NormalRadii :=
  (convex_Ioc (0:ℝ) (1/100:ℝ)).contractibleSpace ⟨1/200,by norm_num⟩

def radialDisk (a : NormalRadii) (u : Circle) : Disk :=
  ⟨(a.val:ℂ)*(u:ℂ),by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos a.property.1,Circle.norm_coe,mul_one]
    exact a.property.2⟩

theorem radialDisk_ne_zero (a : NormalRadii) (u : Circle) : (radialDisk a u:ℂ)≠0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr a.property.1.ne') u.coe_ne_zero

theorem radialTube_avoids_core (b : Bool) (p : NormalRadii×(Circle×Circle)) :
    (⟨(orientedTube b (p.2.1,radialDisk p.1 p.2.2)).val,
      tubeValue_sphere b (orientedParameters (p.2.1,radialDisk p.1 p.2.2))⟩ :
        ClaspSpanning.SphereThree)∉range (sphereCurve b) := by
  rintro ⟨q,he⟩
  have he' : orientedTube b (q,normalZero)=orientedTube b (p.2.1,radialDisk p.1 p.2.2) := by
    rw [orientedTube_center]
    exact Subtype.ext (congrArg (fun s : ClaspSpanning.SphereThree => s.val) he)
  have hh := congrArg (fun p : Torus => (p.2:ℂ))
    ((isClosedEmbedding_orientedTube b).injective he')
  exact radialDisk_ne_zero _ _ hh.symm

/-- The actual frozen reflected tube on all nonzero normal radii. -/
def radialTube (b : Bool) : C(NormalRadii×(Circle×Circle),CurveComplement b) :=
  ⟨fun p => ⟨⟨(orientedTube b (p.2.1,radialDisk p.1 p.2.2)).val,
      tubeValue_sphere b (orientedParameters (p.2.1,radialDisk p.1 p.2.2))⟩,
      radialTube_avoids_core b p⟩,by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_subtype_val.comp
    apply (orientedTube b).continuous.comp
    apply Continuous.prodMk
    · fun_prop
    · apply Continuous.subtype_mk
      exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))⟩

theorem radialTube_fixed_radius (b : Bool) :
    (radialTube b).comp (rightAxis meridianRadius)=torusInComplement b := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  apply Subtype.ext
  have hd : radialDisk meridianRadius p.2=normalCircle p.2 := by
    apply Subtype.ext
    simp [radialDisk,meridianRadius,normalCircle,mul_comm]
  change (orientedTube b (p.1,radialDisk meridianRadius p.2)).val=_
  rw [hd]
  rfl

/-- The radial coordinate contributes zero because its actual interval is
contractible. The remaining map is literally the frozen radius-1/200 torus. -/
theorem radialTube_homology (b : Bool) (a : H1 (NormalRadii×(Circle×Circle))) :
    Hmap (radialTube b) a=Hmap (torusInComplement b) (Hmap (ContinuousMap.snd) a) := by
  have he := product_decomposition meridianRadius ((1:Circle),(1:Circle)) a
  have hz : Hmap (ContinuousMap.fst) a=0 := by
    let := integralSingularHomology_subsingleton_of_contractible 1 (by decide) NormalRadii
    exact Subsingleton.elim _ _
  rw [hz,map_zero,zero_add] at he
  calc
    Hmap (radialTube b) a=Hmap (radialTube b) (Hmap (rightAxis meridianRadius) (Hmap ContinuousMap.snd a)) := congrArg (Hmap (radialTube b)) he.symm
    _ = _ := by rw [←Hmap_comp,radialTube_fixed_radius]

def planePhase : C(puncturedPlane,Circle) :=
  ⟨fun z => FramingInvariant.phase z.val z.property,by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property))⟩

theorem planePhase_circle : planePhase.comp planeCircle=ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  change (q:ℂ)/(‖(q:ℂ)‖:ℂ)=(q:ℂ)
  rw [Circle.norm_coe,Complex.ofReal_one,div_one]

theorem phase_origin_boundary (c : H1 Circle) :
    Hmap planePhase (integralRelativeConnecting 1 puncturedPlane (originDiskClass c))=c := by
  rw [originDiskClass_boundary,←Hmap_comp,planePhase_circle,Hmap_id]

/-- Actual polar coordinates of a nonzero normal parameter, retaining the
longitude that is defined on the full source. -/
def tubeCoordinates {X : Type} [TopologicalSpace X] (A : Set X)
    (longitude : C(X,Circle)) (normal : C(X,ℂ)) (hp : MapsTo normal A puncturedPlane)
    (hn : ∀ x : A, ‖normal x.val‖≤1/100) : C(A,NormalRadii×(Circle×Circle)) :=
  ⟨fun x => (⟨‖normal x.val‖,norm_pos_iff.mpr (hp x.property),hn x⟩,
    longitude x.val,planePhase (singularPairRestriction normal hp x)),by
    apply Continuous.prodMk
    · exact (normal.continuous.comp continuous_subtype_val).norm.subtype_mk _
    · exact (longitude.continuous.comp continuous_subtype_val).prodMk
        (planePhase.continuous.comp (singularPairRestriction normal hp).continuous)⟩

theorem tubeCoordinates_normal {X : Type} [TopologicalSpace X] (A : Set X)
    (longitude : C(X,Circle)) (normal : C(X,ℂ)) (hp : MapsTo normal A puncturedPlane)
    (hn : ∀ x : A, ‖normal x.val‖≤1/100) (x : A) :
    (radialDisk (tubeCoordinates A longitude normal hp hn x).1
      (tubeCoordinates A longitude normal hp hn x).2.2 : ℂ)=normal x.val := by
  change (‖normal x.val‖:ℂ)*(normal x.val/(‖normal x.val‖:ℂ))=normal x.val
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hp x.property)))

/-- The boundary longitude vanishes by the actual pair exact sequence.
The actual radial tube then carries only the normal connecting class. -/
theorem tubeCoordinates_boundary {X : Type} [TopologicalSpace X] (b : Bool) (A : Set X)
    (longitude : C(X,Circle)) (normal : C(X,ℂ)) (hp : MapsTo normal A puncturedPlane)
    (hn : ∀ x : A, ‖normal x.val‖≤1/100) (a : integralRelativeHomology 2 A) :
    Hmap ((radialTube b).comp (tubeCoordinates A longitude normal hp hn))
        (integralRelativeConnecting 1 A a)=
      Hmap (normalMeridian b) (Hmap planePhase
        (integralRelativeConnecting 1 puncturedPlane (integralRelativeHomologyMap 2 normal hp a))) := by
  have hc : ContinuousMap.snd.comp (tubeCoordinates A longitude normal hp hn)=
      pair (longitude.comp (singularSubspaceInclusion A))
        (planePhase.comp (singularPairRestriction normal hp)) := rfl
  have hz : Hmap (longitude.comp (singularSubspaceInclusion A))
      (integralRelativeConnecting 1 A a)=0 := by
    rw [Hmap_comp,(integralRelative_exact_subspace 1 A).apply_apply_eq_zero,map_zero]
  have hnat := LinearMap.congr_fun (integralRelativeConnecting_natural 1 normal hp) a
  change Hmap (singularPairRestriction normal hp) (integralRelativeConnecting 1 A a)=
    integralRelativeConnecting 1 puncturedPlane (integralRelativeHomologyMap 2 normal hp a) at hnat
  rw [Hmap_comp,radialTube_homology,
    ←Hmap_comp (tubeCoordinates A longitude normal hp hn) ContinuousMap.snd,hc,
    pair_homology (1:Circle) (1:Circle),hz,map_zero,zero_add,←Hmap_comp]
  change Hmap (normalMeridian b)
    (Hmap (planePhase.comp (singularPairRestriction normal hp)) (integralRelativeConnecting 1 A a))=_
  rw [Hmap_comp,hnat]

end Poincare4D.ReverseClasp
