import R11FFrame

namespace Poincare4D.R11F

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open OriginalCountableMorseDecomposition
open Section10Skeleton H2R5Port H2R5PortBridge
open Poincare4D.H2R5 (BlueprintR21)
open Poincare4D.H3 Poincare4D.H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

section GenericAction
variable {F : FlowExportR3 B} (Pk : PackageR3 B F)
  {H : ReturnedFamilyR3 Pk.J.toLegacy} {Hm : MinusReturned Pk.d.base}
  (act : OneMoveActionR4 F.flow Pk.d H Hm)

/-- The contradiction reads no H4 Produced or placement witness. It therefore
holds for the same R4 action with the canonical R4 H4 return, too. -/
theorem frozen_belts_active_b_impossible
    (i : ℕ) (j : Fin (Pk.T.Bconstructed i).count) :
    IsEmpty (FinalBeltDataR4 F.flow Pk.a act.Bmove act.whitney) := by
  refine ⟨fun L => ?_⟩
  let z := Pk.a.bsys i
  let p := z.cover.pair j
  let e := (z.a p.j p.first.y).val
  let rawD := (B.core.raw.Bhandles i).descending p.k p.first.x
  have hp : z.casson.map 1 rawD.val = e :=
    (z.d_eq p.k p.first.x).symm.trans
      (congrArg (fun x : Pk.T.N i 7 => x.val) p.first.equal)
  have hs : (act.Bmove i).map 1 rawD.val = e := by
    calc
      (act.Bmove i).map 1 rawD.val = (act.whitney i).map 1 (z.casson.map 1 rawD.val) :=
        full_endpointR4 act i rawD.val
      _ = e := by
        rw [hp]
        exact L.whitney_fixes_a i p.j p.first.y
  have hd : e ∈ (act.Bmove i).map 1 '' (Pk.T.withPostPass Pk.X).Bdescending i p.k := by
    exact ⟨rawD.val, ⟨_, mem_range_self p.first.x, rfl⟩, hs⟩
  have ha : e ∈ (Pk.T.withPostPass Pk.X).Bascending i p.j := by
    have hraw : ((B.core.raw.Bhandles i).ascending p.j p.first.y).val ∈
        (Pk.T.withPostPass Pk.X).Bascending i p.j :=
      ⟨_, mem_range_self p.first.y, rfl⟩
    have h : e = ((B.core.raw.Bhandles i).ascending p.j p.first.y).val := z.a_eq p.j p.first.y
    rw [h]
    exact hraw
  exact disjoint_left.mp (act.offB i p.k p.j) hd ha

end GenericAction

variable {Q : JointExportR4 B} (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk)

/-- The frozen H5 output contains both sides of the active-B contradiction. -/
theorem frozen_h5_active_b_impossible
    (i : ℕ) (j : Fin (Pk.toR3.T.Bconstructed i).count) :
    IsEmpty (H5OutputR4 Pk.toR3 Ho) :=
  ⟨fun I => (frozen_belts_active_b_impossible Pk.toR3 I.b.toOneMove i j).false I.belts⟩

/-- The original output forces all B tower families to be empty. -/
theorem frozen_h5_forces_b_empty (h : H5TargetAtR4 Pk.toR3 Ho) (i : ℕ) :
    (Pk.toR3.T.Bconstructed i).count = 0 := by
  by_contra hn
  obtain ⟨I⟩ := h
  exact (frozen_h5_active_b_impossible Pk Ho i ⟨0,Nat.pos_of_ne_zero hn⟩).false I

end Poincare4D.R11F
