import UnitSelfModel
import UnitSelfCoordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapSelfPairPreservation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitPolarTwistPatch ActualUnitCapIntegerInsertion
open ActualOriginalSameCapBoundaryFrame ActualGlobalBoundaryTwistInsertion ActualIntegerFrequencyTwistPatch
open ActualUnitCapGClearMixedTransfer

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {O : Set X}

lemma old_self_not_mem_room
    (hcol : ∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta))
    (hiso : SourceCollarIsolated cap c beta a O)
    {x y : ℂ} (hx : x∈disk) (hy : y∈disk) (hne : x≠y) (hp : cap x=cap y) :
    cap x∉O ∧ cap y∉O := by
  have hnot : cap x∉O := by
    intro hxo
    have hyo : cap y∈O := hp ▸ hxo
    obtain ⟨hcx,hsx⟩ := hiso x hx hxo
    obtain ⟨hcy,hsy⟩ := hiso y hy hyo
    have he : c (x,beta)=c (y,beta) := (hcol x hcx).symm.trans (hp.trans (hcol y hcy))
    exact hne (congrArg Prod.fst (c.injOn hsx hsy he))
  exact ⟨hnot,fun hyo=>hnot (hp.symm ▸ hyo)⟩

variable [T2Space X] [IsManifold JFour ∞ X]
  {E : PolarRoom cap c theta0 beta a O} {m : ℤ} {caller : ℝ}

lemma old_self_germs (L : UnitCapIntegerInsertionData E m caller)
    (hcol : ∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta))
    (hiso : SourceCollarIsolated cap c beta a O)
    {x y : ℂ} (hx : x∈disk) (hy : y∈disk) (hne : x≠y) (hp : cap x=cap y) :
    (L.capNew=ᶠ[𝓝 x] cap) ∧ (L.capNew=ᶠ[𝓝 y] cap) := by
  have hnot := old_self_not_mem_room hcol hiso hx hy hne hp
  constructor
  · apply L.outside_germ
    intro hf
    exact hnot.1 (old_patch_mem L (L.footprint_inside hf))
  · apply L.outside_germ
    intro hf
    exact hnot.2 (old_patch_mem L (L.footprint_inside hf))

/-- An actual new distinct-source self pair cannot contain a changed source.
Both-changed uses actual rectangle injection; the other case uses true c
source/collar injection and the actual normal1/3 model leaf. -/
lemma new_self_changed_false (L : UnitCapIntegerInsertionData E m caller)
    (hcol : ∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta))
    (hiso : SourceCollarIsolated cap c beta a O)
    {x y : ℂ} (hx : x∈disk) (hy : y∈disk) (hne : x≠y)
    (hp : L.capNew x=L.capNew y) (hc : L.capNew x≠cap x) : False := by
  classical
  obtain ⟨q,hqr,hqV,hqx⟩ := changed_disk_rectangle L hx hc
  have hqxValue := actual_rectangle_value L q hqr hqx
  by_cases hcy : L.capNew y≠cap y
  · obtain ⟨r,hrr,_hrV,hry⟩ := changed_disk_rectangle L hy hcy
    have hryValue := actual_rectangle_value L r hrr hry
    have he : q=r := L.P.patch_injective hqr hrr (hqxValue.symm.trans (hp.trans hryValue))
    exact hne (hqx.symm.trans ((congrArg L.sourceChart he).trans hry))
  · have hey : L.capNew y=cap y := not_ne_iff.mp hcy
    have hxo : L.capNew x∈O := L.changed_in_U x hc
    have hyo : cap y∈O := (hp.trans hey) ▸ hxo
    obtain ⟨hycol,hysrc⟩ := hiso y hy hyo
    have hfit := (L.P.fit q (L.P.rectangle_in hqr)).2
    have heC : c (polarParam theta0 beta (centeredScale L.P.epsilon (multiPatch m q)))=c (y,beta) :=
      (E.formula _).symm.trans (hqxValue.symm.trans (hp.trans (hey.trans (hcol y hycol))))
    have heP := c.injOn (E.source_coordinates _ hfit) hysrc heC
    have hz := polar_second_constant_normal L.P.positive theta0 beta (multiPatch m q) (congrArg Prod.snd heP)
    have hm := unitSelfModelZeroTarget_holds m q hz.1 hz.2
    have heOld : L.capNew x=cap x := hqxValue.trans
      ((congrArg (fun v : ActualUnitPolarTwistPatch.Four=>E.chart (centeredScale L.P.epsilon v)) hm).trans
        ((L.baseline q hqV).trans (congrArg cap hqx)))
    exact hc heOld

lemma new_self_old (L : UnitCapIntegerInsertionData E m caller)
    (hcol : ∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta))
    (hiso : SourceCollarIsolated cap c beta a O)
    {x y : ℂ} (hx : x∈disk) (hy : y∈disk) (hne : x≠y)
    (hp : L.capNew x=L.capNew y) : cap x=cap y := by
  have hxv : L.capNew x=cap x := by
    by_contra h
    exact new_self_changed_false L hcol hiso hx hy hne hp h
  have hyv : L.capNew y=cap y := by
    by_contra h
    exact new_self_changed_false L hcol hiso hy hx hne.symm hp.symm h
  exact hxv.symm.trans (hp.trans hyv)

lemma actual_self_relation (L : UnitCapIntegerInsertionData E m caller)
    (hcol : ∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta))
    (hiso : SourceCollarIsolated cap c beta a O)
    {x y : ℂ} (hx : x∈disk) (hy : y∈disk) (hne : x≠y) :
    L.capNew x=L.capNew y ↔ cap x=cap y := by
  constructor
  · exact new_self_old L hcol hiso hx hy hne
  · intro hp
    have hg := old_self_germs L hcol hiso hx hy hne hp
    exact hg.1.self_of_nhds.trans (hp.trans hg.2.self_of_nhds.symm)

lemma actual_self_germs (L : UnitCapIntegerInsertionData E m caller)
    (hcol : ∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta))
    (hiso : SourceCollarIsolated cap c beta a O)
    {x y : ℂ} (hx : x∈disk) (hy : y∈disk) (hne : x≠y)
    (hp : cap x=cap y ∨ L.capNew x=L.capNew y) :
    (L.capNew=ᶠ[𝓝 x] cap) ∧ (L.capNew=ᶠ[𝓝 y] cap) := by
  apply old_self_germs L hcol hiso hx hy hne
  exact hp.elim id (new_self_old L hcol hiso hx hy hne)
end Poincare4D.ActualUnitCapSelfPairPreservation
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.actual_self_relation
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.actual_self_germs
