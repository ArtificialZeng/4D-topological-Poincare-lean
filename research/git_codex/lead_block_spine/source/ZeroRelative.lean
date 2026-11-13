import ZeroBijective

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open PlacementContract

 theorem negative_coordinates_zero (s : Fin 0 → Bool) (x : Block s) :
    x ∈ negativeFace s ↔ ‖((coordinatesZero s x).1 : Plane)‖ = FiniteKinkPorts.outerRadius 0 := by
  rw [← outside_coordinatesZero s x, negative_outside_zero, coordinatesZero_outside]

 theorem core_edge_zero (s : Fin 0 → Bool) (c : ActualCore s) :
    c.val ∈ negativeFace s ↔ c.val ∈ range
      (fun z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius 0) =>
        FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero)) := by
  constructor
  · intro hc
    have hb := (negative_coordinates_zero s c.val).mp hc
    refine ⟨⟨((coordinatesZero s c.val).1 : Plane), mem_sphere_zero_iff_norm.mpr hb⟩, ?_⟩
    dsimp only
    rw [FiniteCorrectedOuterMark.correctedMark_center]
    exact congrArg Subtype.val (corePointZero_coordinates s c)
  · rintro ⟨z, hz⟩
    change FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero) = c.val at hz
    rw [← hz]
    exact ⟨(z,GlobalPlumbingCore.normalZero), rfl⟩

 theorem product_negative_zero (s : Fin 0 → Bool) (a : PositiveBoundary s) (t : I) :
    cylinderProductZero s (a,t) ∈ negativeFace s ↔ a.val ∈ negativeFace s := by
  rw [negative_coordinates_zero s (cylinderProductZero s (a,t)),
    cylinderProductZero_coordinates, negative_coordinates_zero]

 theorem projection_edge_zero (s : Fin 0 → Bool) :
    MapsTo (collapseZero s) {a | a.val ∈ negativeFace s}
      {c | c.val ∈ range (fun z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius 0) =>
        FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero))} := by
  intro a ha
  apply (core_edge_zero s _).mp
  rw [negative_coordinates_zero]
  change ‖((coordinatesZero s (FiniteKinkPlumbing.outsideInclusion s
    ((coordinatesZero s a.val).1,GlobalPlumbingCore.normalZero))).1 : Plane)‖ = _
  rw [coordinatesZero_outside]
  exact (negative_coordinates_zero s a.val).mp ha

 theorem negative_eq_zero (s : Fin 0 → Bool) : (cylinderZero s) ''
    (mappingCylinderProduct (collapseZero s) ''
      ({a : PositiveBoundary s | a.val ∈ negativeFace s} ×ˢ (univ : Set I)) ∪
     mappingCylinderOriginal (collapseZero s) ''
      {c : ActualCore s | c.val ∈ range
        (fun z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius 0) =>
          FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero))}) = negativeFace s := by
  ext x
  constructor
  · rintro ⟨y, (⟨⟨a,t⟩, ⟨ha,_⟩, rfl⟩ | ⟨c,hc,rfl⟩), rfl⟩
    · exact (product_negative_zero s a t).mpr ha
    · exact (core_edge_zero s c).mpr hc
  · intro hx
    obtain ⟨y, hy⟩ := cylinderMapZero_surjective s x
    obtain ⟨y, rfl⟩ := Quot.exists_rep y
    cases y with
    | inl p =>
      refine ⟨mappingCylinderProduct (collapseZero s) p, Or.inl ⟨p, ?_, rfl⟩, hy⟩
      exact ⟨(product_negative_zero s p.1 p.2).mp (hy.symm ▸ hx), mem_univ _⟩
    | inr c =>
      refine ⟨mappingCylinderOriginal (collapseZero s) c, Or.inr ⟨c, ?_, rfl⟩, hy⟩
      change c.val = x at hy
      exact (core_edge_zero s c).mp (hy.symm ▸ hx)

 def blockSpineZero (s : Fin 0 → Bool) : BlockSpine s where
  collapse := collapseZero s
  cylinder := cylinderZero s
  core_eq := fun _ => rfl
  boundary_eq := cylinderProductZero_one s
  corner_eq := corner_eq_zero s
  projection_edge := projection_edge_zero s
  negative_eq := negative_eq_zero s

end Poincare4D.BlockSpineConstruction
