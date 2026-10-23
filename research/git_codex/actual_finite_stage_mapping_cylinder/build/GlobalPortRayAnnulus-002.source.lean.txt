import GlobalPortRayTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualGlobalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder ActualStageSpineRelativeCollapse
open ActualMultiportAnnularNext ActualMultiportAnnularProof ActualOriginalPortRay
variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

def annularRay (k : Fin n) : C(annulus sign W R hscope k × unitInterval,Block sign) where
  toFun p := let a := (annulusHomeomorph sign W R hscope hr hRW k).symm p.1
    portRay sign k (W k) (R k) (hscope k)
      ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k)
      (a.1,(a.2.1,(a.2.2,p.2)))
  continuous_toFun := by
    apply (portRay sign k (W k) (R k) (hscope k)
      ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k)).continuous.comp
    have ha := (annulusHomeomorph sign W R hscope hr hRW k).symm.continuous.comp
      (continuous_fst : Continuous (fun p : annulus sign W R hscope k × unitInterval => p.1))
    exact ha.fst.prodMk (ha.snd.fst.prodMk (ha.snd.snd.prodMk continuous_snd))

theorem annularRay_param (k : Fin n) (z : loopCircle) (q : NormalDirection) (u t : unitInterval) :
    annularRay sign W R hscope hr hRW k
      (annulusHomeomorph sign W R hscope hr hRW k (z,(q,u)),t) =
    portRay sign k (W k) (R k) (hscope k)
      ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k) (z,(q,(u,t))) := by
  dsimp only [annularRay,ContinuousMap.coe_mk]
  rw [Homeomorph.symm_apply_apply]

theorem annularRay_one (k : Fin n) (b : annulus sign W R hscope k) :
    annularRay sign W R hscope hr hRW k (b,1) = b.val.val := by
  obtain ⟨⟨z,q,u⟩,rfl⟩ := (annulusHomeomorph sign W R hscope hr hRW k).surjective b
  rw [annularRay_param,portRay_one]
  rfl

theorem annularRay_zero (k : Fin n) (b : annulus sign W R hscope k) :
    annularRay sign W R hscope hr hRW k (b,0) ∈ ActualMultiportCoreNDR.allPortSpine sign := by
  obtain ⟨⟨z,q,u⟩,rfl⟩ := (annulusHomeomorph sign W R hscope hr hRW k).surjective b
  rw [annularRay_param]
  rcases portRay_zero_mem sign k (W k) (R k) (hscope k)
    ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k) z q u with hc | ⟨⟨z',t⟩,he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨k,z',t,he⟩

/-- The closed-cover overlap is exactly the UNCHANGED outer ray boundary. -/
theorem annular_param_outer (k : Fin n) (z : loopCircle) (q : NormalDirection) (u : unitInterval)
    (hb : (annulusHomeomorph sign W R hscope hr hRW k (z,(q,u))).val ∈ exterior sign W R hscope) : u=1 := by
  have hm : (annulusHomeomorph sign W R hscope hr hRW k (z,(q,u))).val ∈ rim sign W R hscope k := by
    rw [←annulus_inter_exterior sign W R hscope hr k]
    exact ⟨(annulusHomeomorph sign W R hscope hr hRW k (z,(q,u))).property,hb⟩
  obtain ⟨p,hp,he⟩ := hm
  change widePositiveChart sign k (W k) (hscope k) p =
    widePositiveChart sign k (W k) (hscope k)
      (z,annulusNormal sign k (W k) (R k) (hRW k) (hr k) q u) at he
  have hi := (isOpenEmbedding_widePositiveChart sign k (W k) (hscope k)).injective he
  have hn := congrArg (fun v : TubeCoordinates (W k) => ‖(v.2:Plane)‖) hi
  change ‖(p.2:Plane)‖ = ‖(annulusNormal sign k (W k) (R k) (hRW k) (hr k) q u:Plane)‖ at hn
  rw [annulusNormal_norm] at hn
  have hp' : ‖(p.2:Plane)‖=R k := hp
  apply Subtype.ext
  change (u:ℝ)=1
  have hd := hr k
  nlinarith [u.property.2]

theorem annularRay_exterior (k : Fin n) (b : annulus sign W R hscope k)
    (hb : b.val ∈ exterior sign W R hscope) (t : unitInterval) :
    annularRay sign W R hscope hr hRW k (b,t) = blockRay sign (b.val,t) := by
  obtain ⟨⟨z,q,u⟩,rfl⟩ := (annulusHomeomorph sign W R hscope hr hRW k).surjective b
  obtain rfl := annular_param_outer sign W R hscope hr hRW k z q u hb
  rw [annularRay_param,portRay_outer]
  change blockRay sign (widePositiveChart sign k (W k) (hscope k)
    (z,normalPoint (W k) (R k) ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) q 1),t) = _
  have hn : normalPoint (W k) (R k) ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k))
      (hRW k) q 1 = annulusNormal sign k (W k) (R k) (hRW k) (hr k) q 1 := by
    apply Subtype.ext
    change (R k*(1:ℝ)) • (q:Plane) =
      (ExplicitFiniteGeneratorTubes.radius sign k+(R k-ExplicitFiniteGeneratorTubes.radius sign k)*(1:ℝ)) • (q:Plane)
    congr 1
    ring
  rw [hn]
  rfl

#print axioms annularRay_exterior
end Poincare4D.ActualGlobalPortRay
