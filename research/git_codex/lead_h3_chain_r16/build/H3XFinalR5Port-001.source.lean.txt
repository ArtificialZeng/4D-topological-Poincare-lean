import H3XStatementsR5Final

/-! The merged phases feed the exact master R3 package and its Casson read. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5Port H2R5PortBridge H3 H345
open FiniteBranchingPlumbingTower Consumers ThreadingContract

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core)

def requestFamilyOfR5
    (M : CanonicalMiddleR5 I T) (Ps : CanonicalPassR5 I T M) (D : CanonicalTowersR5 I T M Ps) :
    RequestFamily Ps.N Ps.C D.X where
  BsourceFrame := M.BsourceFrame
  BtargetFrame := M.BtargetFrame
  Bsource := M.Bsource
  Btarget := M.Btarget
  Bmorse i j :=
    { flow := I.draft.flow.flow
      sourceHeight := M.M1_height i
      targetHeight := M.N7_height i
      source_level := fun x => M.M1_level i ⟨x.val, (M.a.xsys i).thread_level ▸ x.property⟩
      target_level := M.N7_level i
      protectedSet := M.Bprotected i j
      radius := M.Bradius i j
      radius_ok := M.Bradius_ok i j }
  Xmorse i j :=
    { flow := I.draft.flow.flow
      sourceHeight := M.M2_height i
      targetHeight := M.M2_height i
      source_level := M.M2_level i
      target_level := M.M2_level i
      protectedSet := D.Xprotected i j
      radius := D.Xradius i j
      radius_ok := D.Xradius_ok i j }

def h3dCertOfR5
    (M : CanonicalMiddleR5 I T) (Ps : CanonicalPassR5 I T M) (D : CanonicalTowersR5 I T M Ps) :
    H3dCertificateR3 I.draft.flow.flow M.a D.X (requestFamilyOfR5 I T M Ps D) where
  base :=
    { not_moved := D.not_moved
      same_height := fun _ _ => rfl
      negligible := D.negligible
      Battachment := M.Battachment
      Bshadows_disjoint := M.Bshadows_disjoint
      plus_pushed := M.plus_pushed
      minusRequest := M.minusRequest
      minus_source := M.minus_source
      minus_target := M.minus_target
      minus_attachment := M.minus_attachment
      minus_pushed := M.minus_pushed
      minus_shadows_disjoint := M.minus_shadows_disjoint
      B_flow := fun _ _ => rfl
      X_flow := fun _ _ => rfl
      minus_flow := M.minus_flow
      X_off_D := D.X_off_D
      X_off_A := D.X_off_A
      X_off_plus := D.X_off_plus
      X_off_minus := D.X_off_minus
      Xshadow_injective := D.Xshadow_injective
      Xshadow_off_sheets := D.Xshadow_off_sheets
      Xshadow_off_towers := D.Xshadow_off_towers
      Xshadows_disjoint := D.Xshadows_disjoint
      Xshadow_off_copies := D.Xshadow_off_copies }
  plus_collar_off i j st :=
    ⟨Ps.pass_off_plus_collar i j st, M.origD_off_plus_collar i j st,
     D.X_off_plus_collar i j st, D.Xshadow_off_plus_collar i j st⟩
  minus_collar_off i j st :=
    ⟨Ps.pass_off_minus_collar i j st, M.origD_off_minus_collar i j st,
     D.X_off_minus_collar i j st, D.Xshadow_off_minus_collar i j st⟩

def canonicalTowerRead (M : CanonicalMiddleR5 I T)
    (Ps : CanonicalPassR5 I T M) (D : CanonicalTowersR5 I T M Ps) :
    TowersAtR5 I T M.toMiddleAtR5 Ps.toPassAtR5 :=
  ⟨D.X, requestFamilyOfR5 I T M Ps D, h3dCertOfR5 I T M Ps D⟩

def CanonicalPackageR5.toAccepted (p : CanonicalPackageR5 I T) : PackageAtR5 I T :=
  ⟨p.middle.toMiddleAtR5, p.ident, p.pass.toPassAtR5,
    canonicalTowerRead I T p.middle p.pass p.towers⟩

theorem CanonicalPackageR5.selected_middle (p : CanonicalPackageR5 I T) :
    ((p.toAccepted I T).toR3 I T).T = T := rfl

theorem CanonicalPackageR5.casson (p : CanonicalPackageR5 I T) :
    CassonExtensionAtR5 I T (p.toAccepted I T) :=
  ⟨p.middle.casson_N7_shell, p.middle.casson_N7_boundary⟩

#print axioms requestFamilyOfR5
#print axioms h3dCertOfR5
#print axioms canonicalTowerRead
#print axioms CanonicalPackageR5.toAccepted
#print axioms CanonicalPackageR5.selected_middle
#print axioms CanonicalPackageR5.casson
end Poincare4D.H3X
