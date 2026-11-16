import B7AMap
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.B7A
open PlacementContract BlockSpineConstruction DifferentialGeometry.Topology
variable {n : ℕ} (s : Fin n → Bool)
theorem positive_height (a : PositiveBoundary s) : height s a.val = 1 := by
  rw [← (BlockSpineInstances.blockSpine s).boundary_eq a]
  exact height_product s a 1

theorem explicit_positive (count : Fin n → ℕ) (k : Fin n)
    (p : FiniteKinkPorts.OuterTorus (count k)) :
    CoreFramedTubeBridge.explicitAttachMap s count k p ∈ positiveFace s := by
  apply subset_closure
  constructor
  · exact ExplicitFiniteGeneratorTubes.tube_mem_boundary s k _
  · exact FiniteSpinesAssembly.actualMap_not_negative s _

theorem core_not_attach (count : Fin n → ℕ) (k : Fin n)
    (p : ActualCore s) : p.val ∉ range (CoreFramedTubeBridge.explicitAttachMap s count k) := by
  rintro ⟨q,hq⟩
  have h0 := height_core s p
  have h1 := positive_height s ⟨_,explicit_positive s count k q⟩
  change height s (CoreFramedTubeBridge.explicitAttachMap s count k q) = 1 at h1
  rw [hq] at h1
  linarith

theorem connecting_attach_normal_zero (count : Fin n → ℕ) (k l : Fin n)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (count l)))
    (e : PositiveBoundary s)
    (he : e.val = CoreFramedTubeBridge.explicitAttachMap s count l (z,GlobalPlumbingCore.normalZero))
    (t : unitInterval) (p : FiniteKinkPorts.OuterTorus (count k))
    (hp : (BlockSpineInstances.blockSpine s).cylinder
      (mappingCylinderProduct (BlockSpineInstances.blockSpine s).collapse (e,t)) =
      CoreFramedTubeBridge.explicitAttachMap s count k p) :
    p.2 = GlobalPlumbingCore.normalZero := by
  have ht := height_product s e t
  have h1 := positive_height s ⟨_,explicit_positive s count k p⟩
  change height s (CoreFramedTubeBridge.explicitAttachMap s count k p) = 1 at h1
  change height s ((BlockSpineInstances.blockSpine s).cylinder
    (mappingCylinderProduct (BlockSpineInstances.blockSpine s).collapse (e,t))) = t.val at ht
  rw [hp,h1] at ht
  have ht1 : t = 1 := Subtype.ext ht.symm
  subst t
  have hb : (BlockSpineInstances.blockSpine s).cylinder
      (mappingCylinderProduct (BlockSpineInstances.blockSpine s).collapse (e,1)) = e.val :=
    (BlockSpineInstances.blockSpine s).boundary_eq e
  rw [hb,he] at hp
  have hkl : k = l := by
    by_contra h
    exact disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tubes s h)
      ⟨_,hp.symm⟩ ⟨_,rfl⟩
  subst l
  exact (congrArg Prod.snd ((CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap s count k).injective hp)).symm

end Poincare4D.B7A
