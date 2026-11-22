import WhiteheadBoundaryPolar
import DifferentialGeometry.Topology.PlanarJordan.Regions

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Topology Metric Schoenflies
open ActualSignedRamifiedDesignBridge (Parameters)

private theorem closed_inside_simplyConnected {J : Set Plane} (hJ : IsJordanCurve J) :
    SimplyConnectedSpace (closure (inside J)) := by
  obtain ⟨e⟩ := hJ.homeomorph_modelCurve
  obtain ⟨f,g,hfg,_⟩ := exists_isHomeoOn_of_homeomorph e
  obtain ⟨F,G,hFG,_⟩ := squareExtension _ f g hJ hfg
  have he : J ∪ inside J = closure (inside J) := by
    rw [(IsRegionOf.inside J).closure_eq (jordan_curve_theorem hJ),union_comm]
  rw [he] at hFG
  let E : closure (inside J) ≃ₜ Plane.closedSquare 0 1 :=
    { toFun z := ⟨F z,hFG.mapsTo z.property⟩
      invFun z := ⟨G z,hFG.mapsTo_inv z.property⟩
      left_inv z := Subtype.ext (hFG.invOn.1 z.property)
      right_inv z := Subtype.ext (hFG.invOn.2 z.property)
      continuous_toFun := hFG.continuousOn.domRestrict.subtype_mk _
      continuous_invFun := hFG.continuousOn_inv.domRestrict.subtype_mk _ }
  let : ContractibleSpace (Plane.closedSquare 0 1) :=
    (Plane.convex_closedSquare 0 1).contractibleSpace
      ⟨0,Plane.openSquare_subset_closedSquare 0 1 (Plane.mem_openSquare_self zero_lt_one)⟩
  exact E.toHomotopyEquiv.simplyConnectedSpace

private theorem fundamentalGroup_map_via_simplyConnected {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [SimplyConnectedSpace Z]
    (f : C(X,Z)) (g : C(Z,Y)) (j : C(X,Y)) (hj : g.comp f = j)
    (x : X) (h : FundamentalGroup X x) : FundamentalGroup.map j x h = 1 := by
  subst j
  obtain ⟨p,hp⟩ := Quotient.mk_surjective h.toPath
  have he : FundamentalGroup.fromPath ⟦p⟧ = h := by rw [hp]
  rw [← he]
  have H := (SimplyConnectedSpace.paths_homotopic
    (p.map f.continuous) (Path.refl (f x))).map g
  have hr : (Path.refl (f x)).map g.continuous = Path.refl (g (f x)) := by
    apply Path.ext
    rfl
  have H' : (p.map (g.comp f).continuous).Homotopic (Path.refl (g (f x))) := by
    simpa only [Path.map_map,hr] using H
  exact congrArg FundamentalGroup.fromPath (Quotient.sound H')

variable {d : C(Disk, Parameters)} {c : BoundaryBicollar d} (a : EdgeCollarLift c)

theorem centre_separator : IsSeparating (planarCurve a) :=
  jordan_curve_theorem (centre_isJordan a)

theorem zero_not_on_centre : (0 : Plane) ∉ planarCurve a := by
  rintro ⟨x,hx⟩
  exact (planePolar (liftedCentre a x)).property hx

/-- Essentiality in the exact torus forces the origin into the bounded
Jordan region of the lifted circle. Otherwise the boundary factors
through the simply connected closed Jordan disk in the punctured plane. -/
theorem zero_inside_of_essential (h : EssentialBoundary c) :
    0 ∈ inside (planarCurve a) := by
  classical
  by_cases h₀ : 0 ∈ inside (planarCurve a)
  · exact h₀
  · exfalso
    let J := planarCurve a
    let K := closure (inside J)
    have heq : K = inside J ∪ J := (IsRegionOf.inside J).closure_eq (centre_separator a)
    have hK : (0 : Plane) ∉ K := by
      rw [heq]
      exact fun hz => hz.elim h₀ (zero_not_on_centre a)
    have hf (z : DiskEdge) : planarCentre a z ∈ K := by
      rw [heq]
      exact Or.inr (mem_range_self z)
    let f : C(DiskEdge,K) :=
      ⟨fun z => ⟨planarCentre a z,hf z⟩, (planarCentre_embedding a).continuous.subtype_mk hf⟩
    have hk (z : K) : z.val ∈ ({0} : Set Plane)ᶜ := fun hz =>
      hK ((mem_singleton_iff.mp hz) ▸ z.property)
    let k : C(K,PuncturedPlane) :=
      ⟨fun z => ⟨z.val,hk z⟩,continuous_subtype_val.subtype_mk hk⟩
    let g : C(K,outerBoundary) := planeProjection.comp k
    have hb : g.comp f = boundaryMap c := by
      apply DFunLike.ext
      intro x
      exact planeProjection_centre a x
    let : SimplyConnectedSpace K := closed_inside_simplyConnected (centre_isJordan a)
    obtain ⟨x,γ,hγ⟩ := h
    exact hγ (fundamentalGroup_map_via_simplyConnected f g (boundaryMap c) hb x γ)

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
