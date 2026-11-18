import WhiteheadDiskCutGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Topology CategoryTheory Real
open ActualSignedRamifiedDesignBridge (Parameters)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

private def angularProjection : C(Parameters, Real.Angle) := ContinuousMap.fst

private def angularSection (x : Parameters) : C(Real.Angle, Parameters) :=
  ⟨fun a => (a,x.2),continuous_id.prodMk continuous_const⟩

private theorem mapAngular_surjective (x : Parameters) :
    Function.Surjective (FundamentalGroup.map angularProjection x) := by
  intro g
  refine ⟨FundamentalGroup.map (angularSection x) x.1 g, ?_⟩
  obtain ⟨p,hp⟩ := Quotient.mk_surjective g.toPath
  have he : FundamentalGroup.fromPath ⟦p⟧ = g := by rw [hp]
  rw [← he]
  change FundamentalGroup.fromPath
    ⟦(p.map (angularSection x).continuous).map angularProjection.continuous⟧ =
    FundamentalGroup.fromPath ⟦p⟧
  congr 2

private theorem mapAngular_injective (x : Parameters) :
    Function.Injective (FundamentalGroup.map angularProjection x) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have := disk_contractible
  obtain ⟨p,hp⟩ := Quotient.mk_surjective g.toPath
  have he : FundamentalGroup.fromPath ⟦p⟧ = g := by rw [hp]
  rw [← he] at hg ⊢
  have h₁ := congrArg FundamentalGroup.toPath hg
  change (⟦p.map continuous_fst⟧ : Path.Homotopic.Quotient x.1 x.1) =
    ⟦Path.refl x.1⟧ at h₁
  obtain ⟨H⟩ := Quotient.exact h₁
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_snd) (Path.refl x.2)
  let joint : p.Homotopy (Path.refl x) :=
    { toContinuousMap := H.toContinuousMap.prodMk K.toContinuousMap
      map_zero_left t := Prod.ext (H.map_zero_left t) (K.map_zero_left t)
      map_one_left t := Prod.ext (H.map_one_left t) (K.map_one_left t)
      prop' s t ht := Prod.ext (H.prop' s t ht) (K.prop' s t ht) }
  exact congrArg FundamentalGroup.fromPath
    (Quotient.sound (show p.Homotopic (.refl x) from ⟨joint⟩))

/-- The parent group is infinite cyclic at the supplied native ambient basepoint. -/
def parentWinding (x : Parameters) : FundamentalGroup Parameters x ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective (FundamentalGroup.map angularProjection x)
      ⟨mapAngular_injective x,mapAngular_surjective x⟩).trans (AddCircle.windingNumberIso x.1)

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
