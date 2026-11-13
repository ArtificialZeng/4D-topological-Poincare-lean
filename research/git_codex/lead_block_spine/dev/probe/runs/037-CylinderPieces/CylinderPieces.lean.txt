import ActualCoreMembership
import LocalCylinderCover

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContract
variable {n : ℕ}

 def outsideRun (t : I) (p : FiniteKinkPorts.Outside n) : FiniteKinkPorts.Outside n :=
  (p.1,scaleNormal t p.2)

 def localRun (s : Fin n → Bool) (t : I) (p : FiniteKinkPlumbing.LocalPatches s) :
    FiniteKinkPlumbing.LocalPatches s :=
  ⟨p.1,GlobalPlumbingRetraction.localHomotopy (s p.1) (unitInterval.symm t,p.2)⟩

 theorem homotopy_outsideRun (s : Fin n → Bool) (t : I) (p : FiniteKinkPorts.Outside n) :
    FiniteKinkRetraction.homotopyFun s (unitInterval.symm t,FiniteKinkPlumbing.outsideInclusion s p) =
      FiniteKinkPlumbing.outsideInclusion s (outsideRun t p) := by
  rw [FiniteKinkRetraction.homotopyFun_outside]
  apply congrArg (FiniteKinkPlumbing.outsideInclusion s)
  refine Prod.ext rfl (Subtype.ext ?_)
  change (1-(unitInterval.symm t : ℝ)) • (p.2 : Plane) = (t : ℝ) • (p.2 : Plane)
  rw [unitInterval.coe_symm_eq]
  congr 1
  ring

 theorem homotopy_localRun (s : Fin n → Bool) (t : I) (p : FiniteKinkPlumbing.LocalPatches s) :
    FiniteKinkRetraction.homotopyFun s (unitInterval.symm t,FiniteKinkPlumbing.localsInclusion s p) =
      FiniteKinkPlumbing.localsInclusion s (localRun s t p) := rfl

 theorem localPort_min (b : Bool) (a : GlobalSelfPlumbing.Ports) :
    min ‖(localCoordinates b (GlobalSelfPlumbing.localPorts b a) : KinkyPlumbing.Ambient).1‖
      ‖(localCoordinates b (GlobalSelfPlumbing.localPorts b a) : KinkyPlumbing.Ambient).2‖ = ‖(a.2.2 : Plane)‖ := by
  change min ‖(KinkyPlumbing.closedRealization b _ (GlobalSelfPlumbing.localPorts b a)).1‖
    ‖(KinkyPlumbing.closedRealization b _ (GlobalSelfPlumbing.localPorts b a)).2‖ = _
  rw [GlobalPlumbingCore.localPorts_realization]
  have hw : ‖(a.2.2 : Plane)‖ ≤ portRadius :=
    (mem_closedBall_zero_iff.mp a.2.2.2).trans (by norm_num [normalRadius,portRadius])
  have hz := mem_sphere_zero_iff_norm.mp a.2.1.2
  rcases a with ⟨c,z,w⟩
  dsimp only at hw hz
  cases c <;> simp [KinkyPlumbing.signedSwap_apply,hz] <;> simpa only [portRadius,one_div] using hw

 def heightRep (s : Fin n → Bool) :
    FiniteKinkPlumbing.LocalPatches s ⊕ FiniteKinkPorts.Outside n → ℝ :=
  Sum.elim (fun p => min ‖(localCoordinates (s p.1) p.2 : KinkyPlumbing.Ambient).1‖
      ‖(localCoordinates (s p.1) p.2 : KinkyPlumbing.Ambient).2‖ / normalRadius)
    (fun p => ‖(p.2 : Plane)‖ / normalRadius)

 theorem heightRep_rel (s : Fin n → Bool) (p q : FiniteKinkPlumbing.LocalPatches s ⊕ FiniteKinkPorts.Outside n)
    (h : adjunctionRel (FiniteKinkPlumbing.localPorts s) FiniteKinkPorts.outsidePort p q) :
    heightRep s p = heightRep s q := by
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · change min ‖(localCoordinates (s a.1.1) (GlobalSelfPlumbing.localPorts (s a.1.1) (a.1.2,a.2)) : KinkyPlumbing.Ambient).1‖
      ‖(localCoordinates (s a.1.1) (GlobalSelfPlumbing.localPorts (s a.1.1) (a.1.2,a.2)) : KinkyPlumbing.Ambient).2‖ / normalRadius = _
    rw [localPort_min]
    rfl
  · change _ = min ‖(localCoordinates (s a.1.1) (GlobalSelfPlumbing.localPorts (s a.1.1) (a.1.2,a.2)) : KinkyPlumbing.Ambient).1‖
      ‖(localCoordinates (s a.1.1) (GlobalSelfPlumbing.localPorts (s a.1.1) (a.1.2,a.2)) : KinkyPlumbing.Ambient).2‖ / normalRadius
    rw [localPort_min]
    rfl

 def height (s : Fin n → Bool) : C(Block s,ℝ) :=
  ⟨Quot.lift (heightRep s) (heightRep_rel s), by
    apply continuous_adjunction_lift _ _ (heightRep_rel s)
    apply Continuous.sumElim
    · apply continuous_sigma
      intro k
      have he : Continuous (fun p : GlobalSelfPlumbing.LocalPatch (s k) =>
          (localCoordinates (s k) p : KinkyPlumbing.Ambient)) :=
        continuous_subtype_val.comp (localCoordinates (s k)).continuous
      exact (((continuous_fst.comp he).norm.min (continuous_snd.comp he).norm).div_const normalRadius)
    · exact ((continuous_subtype_val.comp continuous_snd).norm.div_const normalRadius)⟩

 theorem height_product (s : Fin n → Bool) (a : PositiveBoundary s) (t : I) :
    height s (cylinderProductCandidate s (a,t)) = (t : ℝ) := by
  have ha : a.val ∈ positiveFace s := a.property
  rw [positive_eq_model] at ha
  rcases ha with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
  · change height s (FiniteKinkRetraction.homotopyFun s (unitInterval.symm t,a.val)) = _
    rw [← he,homotopy_localRun]
    change min ‖(localCoordinates (s p.1) (GlobalPlumbingRetraction.localHomotopy (s p.1) (unitInterval.symm t,p.2)) : KinkyPlumbing.Ambient).1‖
      ‖(localCoordinates (s p.1) (GlobalPlumbingRetraction.localHomotopy (s p.1) (unitInterval.symm t,p.2)) : KinkyPlumbing.Ambient).2‖ / normalRadius = _
    rw [localCoordinates_homotopy,localCylinder_min t _ ((localBoundary_iff_rim (s p.1) p.2).mp hp)]
    exact mul_div_cancel_right₀ _ (by norm_num [normalRadius])
  · change height s (FiniteKinkRetraction.homotopyFun s (unitInterval.symm t,a.val)) = _
    rw [← he,homotopy_outsideRun]
    change ‖(t : ℝ) • (p.2 : Plane)‖ / normalRadius = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1,hp]
    exact mul_div_cancel_right₀ _ (by norm_num [normalRadius])

 theorem height_core (s : Fin n → Bool) (c : ActualCore s) : height s c.val = 0 := by
  have hc := c.property
  change c.val ∈ range (FiniteKinkCore.coreDisk s) at hc
  rw [FiniteKinkRetraction.range_coreDisk] at hc
  rcases hc with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
  · rw [← he]
    change ‖(p.2 : Plane)‖ / normalRadius = 0
    rw [hp,norm_zero,zero_div]
  · rw [← he]
    change min ‖(localCoordinates (s p.1) p.2 : KinkyPlumbing.Ambient).1‖
      ‖(localCoordinates (s p.1) p.2 : KinkyPlumbing.Ambient).2‖ / normalRadius = 0
    rcases hp with hp | hp <;>
      simp [show KinkyPlumbing.closedRealization (s p.1) _ p.2 =
        (localCoordinates (s p.1) p.2 : KinkyPlumbing.Ambient) from rfl] at hp
    · rw [hp,norm_zero,min_eq_left (norm_nonneg _),zero_div]
    · rw [hp,norm_zero,min_eq_right (norm_nonneg _),zero_div]

end Poincare4D.BlockSpineConstruction
