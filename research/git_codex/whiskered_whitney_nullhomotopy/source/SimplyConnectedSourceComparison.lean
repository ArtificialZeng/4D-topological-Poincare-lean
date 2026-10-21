import WhiskeredGroupoidComparison

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.WhiskeredWhitney
universe u v w

/-- With fixed whiskers and fixed source preimages, the actual based group
label is independent of the auxiliary source paths. -/
theorem whiskered_label_source_choice {X : Type u} {Y : Type v} {V : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    {f : C(X,V)} {g : C(Y,V)} (W : SheetWhiskers f g) {a : X} {b : Y}
    (h : f a = g b) (p p' : Path W.leftAnchor a) (q q' : Path W.rightAnchor b) :
    whiskeredIntersectionLabel W h p q = whiskeredIntersectionLabel W h p' q' := by
  have hl := (Path.Homotopic.refl W.left).hcomp
    ((SimplyConnectedSpace.paths_homotopic p p').map f)
  have hr := ((Path.Homotopic.refl W.right).hcomp
    ((SimplyConnectedSpace.paths_homotopic q q').map g)).pathCast rfl h
  unfold whiskeredIntersectionLabel
  exact congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.mpr (hl.hcomp hr.symm₂))

/-- Source simple connectivity compares the actual source paths. Equality of
the separately defined whiskered labels then compares the actual mapped arcs. -/
theorem mapped_source_paths_homotopic_of_labels
    {X : Type u} {Y : Type v} {V : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X,V)) (g : C(Y,V)) (W : SheetWhiskers f g)
    {aₓ aᵧ : X} {bₓ bᵧ : Y} (hₓ : f aₓ = g bₓ) (hᵧ : f aᵧ = g bᵧ)
    (pₓ : Path W.leftAnchor aₓ) (pᵧ : Path W.leftAnchor aᵧ)
    (qₓ : Path W.rightAnchor bₓ) (qᵧ : Path W.rightAnchor bᵧ)
    (p : Path aₓ aᵧ) (q : Path bₓ bᵧ)
    (he : whiskeredIntersectionLabel W hₓ pₓ qₓ =
      whiskeredIntersectionLabel W hᵧ pᵧ qᵧ) :
    (p.map f.continuous).Homotopic ((q.map g.continuous).cast hₓ hᵧ) := by
  have hf := (Path.Homotopic.refl W.left).hcomp
    ((SimplyConnectedSpace.paths_homotopic (pₓ.trans p) pᵧ).map f)
  have hf' : ((leftApproach W pₓ).trans (p.map f.continuous)).Homotopic
      (leftApproach W pᵧ) := by
    exact (Path.Homotopic.trans_assoc W.left (pₓ.map f.continuous)
      (p.map f.continuous)).trans (by simpa only [Path.map_trans,leftApproach] using hf)
  have hg := (Path.Homotopic.refl W.right).hcomp
    ((SimplyConnectedSpace.paths_homotopic (qₓ.trans q) qᵧ).map g)
  have hg' := (Path.Homotopic.trans_assoc W.right (qₓ.map g.continuous)
    (q.map g.continuous)).trans (by simpa only [Path.map_trans] using hg)
  have hg'' : ((rightApproach W hₓ qₓ).trans
      ((q.map g.continuous).cast hₓ hᵧ)).Homotopic (rightApproach W hᵧ qᵧ) :=
    hg'.pathCast rfl hᵧ
  have hlabels := congrArg FundamentalGroup.toPath he
  change Path.Homotopic.Quotient.mk ((leftApproach W pₓ).trans
      (rightApproach W hₓ qₓ).symm) =
    Path.Homotopic.Quotient.mk ((leftApproach W pᵧ).trans
      (rightApproach W hᵧ qᵧ).symm) at hlabels
  apply Path.Homotopic.Quotient.eq.mp
  apply quotient_labels_force_equal
    (Path.Homotopic.Quotient.mk (leftApproach W pₓ))
    (Path.Homotopic.Quotient.mk (rightApproach W hₓ qₓ))
    (Path.Homotopic.Quotient.mk (leftApproach W pᵧ))
    (Path.Homotopic.Quotient.mk (rightApproach W hᵧ qᵧ))
  · simpa only [Path.Homotopic.Quotient.mk_trans] using
      Path.Homotopic.Quotient.eq.mpr hf'
  · simpa only [Path.Homotopic.Quotient.mk_trans] using
      Path.Homotopic.Quotient.eq.mpr hg''
  · simpa only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]
      using hlabels

theorem genericWhiskeredSourceTarget_holds : genericWhiskeredSourceTarget.{u,v,w} := by
  intro X Y V _ _ _ _ _ f g W aₓ aᵧ bₓ bᵧ hₓ hᵧ pₓ pᵧ qₓ qᵧ p q he
  have h := mapped_source_paths_homotopic_of_labels f g W hₓ hᵧ pₓ pᵧ qₓ qᵧ p q he
  have hn := homotopic_paths_loop_null _ _ h
  exact ⟨h,hn,conjugate_null (leftApproach W pₓ) _ hn⟩

end Poincare4D.WhiskeredWhitney
