import I5XPairedKernel
import I5XThreeDiskAdjunction

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace Metric CategoryTheory
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

private theorem group_map_eq_one_of_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X, Y)) (h : f = g) (x : X) (v : FundamentalGroup X x)
    (hg : FundamentalGroup.map g x v = 1) :
    FundamentalGroup.map f x v = 1 := by
  subst g
  exact hg

theorem twoDiskAdjunctionTarget_holds : twoDiskAdjunctionTarget := by
  intro Z _ _ A hA f hf hi hb hd
  let : PathConnectedSpace CircleSource := inferInstance
  refine ⟨actualAdjunction_pi1Surj A hA f hf hi hb hd, ?_⟩
  intro x
  let B := diskUnion A f
  let S := actualDiskAttachment A hA f hf hi hb hd
  let a := attachedCircle f hf hb
  let e := diskOldHomeo A f
  let eF : C(A, diskOld A f) := ⟨e, e.continuous⟩
  let eR : C(diskOld A f, A) := ⟨e.symm, e.symm.continuous⟩
  let i := inc A B subset_union_left
  let j : C(diskOld A f, B) := ⟨Subtype.val, continuous_subtype_val⟩
  let k : C(Disk 2, B) := ⟨S.f, S.hf⟩
  let b : C(CircleSource, Disk 2) := ⟨Subtype.val, continuous_subtype_val⟩
  apply le_antisymm
  · intro g hg
    have hjg : FundamentalGroup.map eF x g ∈ (FundamentalGroup.map j (eF x)).ker := by
      apply MonoidHom.mem_ker.mpr
      exact (group_map_comp_apply eF j x g).symm.trans (MonoidHom.mem_ker.mp hg)
    have hN := S.pi1_kernel_le_normalClosure (eF x) hjg
    let F := FundamentalGroup.map eR (eF x)
    let N := Subgroup.normalClosure (attachedCircleLoops a x)
    have ha : eR.comp S.sphereMap = a := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      exact actualDiskAttachment_apply_of_mem A hA f hf hi hb hd (sphere_subset_closedBall z.property)
    have hgen : S.sphereLoopClasses (eF x) ⊆ (N.comap F : Set _) := by
      rintro _ ⟨z, v, p, rfl⟩
      apply Subgroup.subset_normalClosure
      let H := congrArg (fun u : C(CircleSource, A) => u z) ha
      let q : Path (a z) x := (p.map eR.continuous).cast H.symm rfl
      refine ⟨z, v, q, ?_⟩
      change transport q (FundamentalGroup.map a z v) =
        FundamentalGroup.map eR (eF x) (transport p (FundamentalGroup.map S.sphereMap z v))
      rw [group_map_transport]
      have hm := transport_map_comp_eq S.sphereMap eR a ha q v
      have hq : q.cast H rfl = p.map eR.continuous := by ext t; rfl
      rw [hq] at hm
      exact hm.symm
    let : N.Normal := inferInstanceAs (Subgroup.normalClosure (attachedCircleLoops a x)).Normal
    let : (N.comap F).Normal := Subgroup.Normal.comap (inferInstance : N.Normal) F
    have hm := Subgroup.normalClosure_le_normal hgen hN
    have hFm : F (FundamentalGroup.map eF x g) = g := by
      rcases g with ⟨g⟩
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
      apply CategoryTheory.End.ext
      have hpath : (p.map eF.continuous).map eR.continuous = p := by
        apply Path.ext
        funext t
        exact e.symm_apply_apply (p t)
      exact congrArg Path.Homotopic.Quotient.mk hpath
    change F (FundamentalGroup.map eF x g) ∈ N at hm
    rwa [hFm] at hm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨z, v, p, rfl⟩
    apply MonoidHom.mem_ker.mpr
    rw [group_map_transport]
    have hia : i.comp a = k.comp b := by
      apply ContinuousMap.ext
      intro w
      apply Subtype.ext
      exact (actualDiskAttachment_apply_of_mem A hA f hf hi hb hd
        (sphere_subset_closedBall w.property)).symm
    have hv : FundamentalGroup.map i (a z) (FundamentalGroup.map a z v) = 1 := by
      let : SimplyConnectedSpace (Disk 2) := SimplyConnectedSpace.ofContractible _
      have hcomp := group_map_comp_apply b k z v
      have hg : FundamentalGroup.map b z v = 1 := Subsingleton.elim _ _
      rw [hg, map_one] at hcomp
      exact (group_map_comp_apply a i z v).symm.trans
        (group_map_eq_one_of_eq (i.comp a) (k.comp b) hia z v hcomp)
    rw [hv, map_one]

end Poincare4D.H1.Handle.I5X
