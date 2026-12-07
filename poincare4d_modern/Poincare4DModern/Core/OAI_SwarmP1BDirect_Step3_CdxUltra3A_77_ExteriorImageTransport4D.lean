import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_76_BaseRestTransport4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_16_RebuiltHandleImage4D

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Function
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Branch sign survives the canonical chart transport. -/
theorem cdxUltra3A_rebuilt_isPlus2_transport {T T' : Tower} (dec : SixLevelTowerDecomp T)
    (new : dec.Stage5Idx → TowerStage .partiallyCapped)
    (hTow : T' = dec.rebuildTower new) (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec new)
    (hr1 : dec'.r₁ = dec.r₁) (hr2 : ∀ i, dec'.r₂ i = dec.r₂ (hr1 ▸ i))
    (i : dec'.r₁.Outlet) (o : (dec'.r₂ i).Outlet) :
    dec'.isPlus2 o = dec.isPlus2 (hr2 i ▸ o) := by
  subst hTow; subst hDec; rfl

/-- Exact Stage-2/3 root image equality after rebuilding and casting
the actual decomposition, using only equality on the retained body. -/
theorem cdxUltra3A_rebuilt_root_images_transport
    {T T' : Tower} (dec : SixLevelTowerDecomp T)
    {M : Type*} (Φold Φnew : complexTwoSpace → M)
    (new : dec.Stage5Idx → TowerStage .partiallyCapped)
    (hTow : T' = dec.rebuildTower new) (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec new)
    (hr1 : dec'.r₁ = dec.r₁) (hr2 : ∀ i, dec'.r₂ i = dec.r₂ (hr1 ▸ i))
    (hBody : EqOn Φnew Φold dec.body5Support)
    (i : dec'.r₁.Outlet) (o : (dec'.r₂ i).Outlet) :
    Φnew '' (dec'.r₂ i).surface.image =
      Φold '' (dec.r₂ (hr1 ▸ i)).surface.image ∧
    Φnew '' (dec'.r₃ i o).surface.image =
      Φold '' (dec.r₃ (hr1 ▸ i) (hr2 i ▸ o)).surface.image := by
  subst hTow; subst hDec
  exact ⟨cdxS1_rebuilt_r2_image_eq dec Φold Φnew new hBody i,
    cdxS1_rebuilt_r3_image_eq dec Φold Φnew new hBody i o⟩

/-- Exact local negative branch image, indexed by the actual positive
handle and the canonical negative Stage-5 equivalence. -/
theorem cdxUltra3A_rebuilt_dual_image_route
    {T : Tower} (dec : SixLevelTowerDecomp T) {M : Type*}
    (Φold Φgraft : complexTwoSpace → M)
    (new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (Φnew : {j : dec.Stage5Idx // dec.isPlus5 j = false} → complexTwoSpace → M)
    (hBody : EqOn Φgraft Φold dec.body5Support)
    (hNew : ∀ j, EqOn Φgraft (Φnew j) (new j).support)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet) (hp : dec.isPlus2 o = true) :
    let d := p1bStep3_dualStage2Outlet dec o
    let h : CdxS1PosHandle dec := ⟨i,⟨o,hp⟩⟩
    Φgraft '' ((p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 new)).h₂ i d).support =
      Φold '' routeB07C1_h2Body5 dec i d ∪
      ⋃ q : RouteB07C1MinusIdx dec i o,
        Φnew (cdxS1_posHandleStage5Equiv dec ⟨h,q⟩) ''
          (new (cdxS1_posHandleStage5Equiv dec ⟨h,q⟩)).support := by
  intro d h
  have hm : dec.isPlus2 d = false := cdxUltra3A_dual_isMinus dec o hp
  rw [cdxS1_routeBody5_eq,cdxS1_rebuilt_minus_h2_image_eq dec Φold Φgraft new Φnew hBody hNew i d hm]
  congr 1

/-- Cast the resolved negative image identity through an arbitrary
actual tower/decomposition equation, preserving old handle indices. -/
theorem cdxUltra3A_rebuilt_dual_image_transport
    {T T' : Tower} (dec : SixLevelTowerDecomp T) {M : Type*}
    (Φold Φgraft : complexTwoSpace → M)
    (new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (Φnew : {j : dec.Stage5Idx // dec.isPlus5 j = false} → complexTwoSpace → M)
    (hTow : T' = dec.rebuildTower (dec.replaceMinusStage6 new))
    (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 new))
    (hr1 : dec'.r₁ = dec.r₁) (hr2 : ∀ i, dec'.r₂ i = dec.r₂ (hr1 ▸ i))
    (hBody : EqOn Φgraft Φold dec.body5Support)
    (hNew : ∀ j, EqOn Φgraft (Φnew j) (new j).support)
    (i : dec'.r₁.Outlet) (o : (dec'.r₂ i).Outlet) (hp : dec'.isPlus2 o = true) :
    let i₀ := hr1 ▸ i
    let o₀ := hr2 i ▸ o
    let d₀ := p1bStep3_dualStage2Outlet dec o₀
    let h : CdxS1PosHandle dec :=
      ⟨i₀,⟨o₀,cdxUltra3A_rebuilt_isPlus2_transport dec _ hTow dec' hDec hr1 hr2 i o ▸ hp⟩⟩
    Φgraft '' (dec'.h₂ i (p1bStep3_dualStage2Outlet dec' o)).support =
      Φold '' routeB07C1_h2Body5 dec i₀ d₀ ∪
      ⋃ q : RouteB07C1MinusIdx dec i₀ o₀,
        Φnew (cdxS1_posHandleStage5Equiv dec ⟨h,q⟩) ''
          (new (cdxS1_posHandleStage5Equiv dec ⟨h,q⟩)).support := by
  subst hTow; subst hDec
  exact cdxUltra3A_rebuilt_dual_image_route dec Φold Φgraft new Φnew hBody hNew i o hp

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_rebuilt_isPlus2_transport
#print axioms Poincare4DModern.Core.cdxUltra3A_rebuilt_root_images_transport
#print axioms Poincare4DModern.Core.cdxUltra3A_rebuilt_dual_image_route
#print axioms Poincare4DModern.Core.cdxUltra3A_rebuilt_dual_image_transport
