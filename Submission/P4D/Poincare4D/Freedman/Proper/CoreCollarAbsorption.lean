import Submission.P4D.Port436
import Submission.P4D.Poincare4D.ChartDiskCore
import Submission.P4D.Poincare4D.DiskEmbeddingRetraction
import Submission.P4D.Poincare4D.MappingCylinderFreeEndHEP
import Submission.P4D.DifferentialGeometry.Topology.Collar.Attachment

noncomputable section

/-! A real annulus of two concentric chart disks collars the boundary of the
smaller disk exterior. Its mapping cylinder is absorbed with the entire free
sphere fixed pointwise. No contractibility, smoothness or recognition input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.CoreCollarAbsorption
open Set Metric Topology Function
open DifferentialGeometry.Topology
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

theorem exists_centered_absorption (p : M) :
    ∃ (d : Disk 4 → M) (hd : isChartDisk d), d (diskCenter 4) = p ∧
      ∃ e : MappingCylinder (PunctureCoreRetraction.diskSphereInOutside d
          hd.isClosedEmbedding) ≃ₜ PunctureRadialCore.Core d,
        ∀ b : sphere (0 : Euclidean4) 1,
          e (MappingCylinderFreeEndHEP.freeEnd
            (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding) b) =
            PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b := by
  obtain ⟨D,hD,hDp⟩ := exists_chartDisk_centered p
  obtain ⟨φ,c,R,hφ,hR,hsub,hDformula⟩ := hD
  let r : ℝ := R/2
  have hr : 0 < r := half_pos hR
  have hRr : R = 2*r := by dsimp [r]; ring
  have hsmall : closedBall c r ⊆ φ.target :=
    (closedBall_subset_closedBall (by dsimp [r]; linarith)).trans hsub
  let d : Disk 4 → M := fun z => φ.symm (c+r • (z : Euclidean4))
  have hd : isChartDisk d := ⟨φ,c,r,hφ,hr,hsmall,fun _ => rfl⟩
  let S := sphere (0 : Euclidean4) 1
  let coord : S × unitInterval → Euclidean4 := fun a => c+(r*(1+(a.2:ℝ))) • (a.1:Euclidean4)
  have hnorm (a : S) (t : unitInterval) :
      ‖coord (a,t)-c‖ = r*(1+(t:ℝ)) := by
    dsimp [coord]
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
      (mul_nonneg hr.le (by linarith [t.property.1])),
      mem_sphere_zero_iff_norm.mp a.property,mul_one]
  have hcoord (a : S) (t : unitInterval) : coord (a,t) ∈ φ.target := by
    apply hsub
    rw [mem_closedBall_iff_norm,hnorm]
    rw [hRr]
    nlinarith [t.property.2]
  have hcore (a : S) (t : unitInterval) :
      φ.symm (coord (a,t)) ∈ PunctureRadialCore.Core d := by
    intro hx
    have hh := (mem_image_diskInterior_iff hr hsmall (fun _ => rfl)).mp hx
    rw [φ.right_inv (hcoord a t),hnorm] at hh
    nlinarith [t.property.1]
  have hccont : Continuous coord := by dsimp [coord]; fun_prop
  have hmcont : Continuous (fun a : S × unitInterval => φ.symm (coord a)) :=
    φ.continuousOn_symm.comp_continuous hccont (fun a => hcoord a.1 a.2)
  let collar : C(S × unitInterval,PunctureRadialCore.Core d) :=
    ⟨fun a => ⟨φ.symm (coord a),hcore a.1 a.2⟩,hmcont.subtype_mk _⟩
  have hcollar : IsClosedEmbedding collar := by
    apply collar.continuous.isClosedEmbedding
    rintro ⟨a,t⟩ ⟨b,s⟩ he
    have he' := congrArg (fun x : PunctureRadialCore.Core d => φ x.val) he
    change φ (φ.symm (coord (a,t))) = φ (φ.symm (coord (b,s))) at he'
    rw [φ.right_inv (hcoord a t),φ.right_inv (hcoord b s)] at he'
    have hn := congrArg (fun v => ‖v-c‖) he'
    rw [hnorm,hnorm] at hn
    have hts : t=s := Subtype.ext (by nlinarith)
    subst s
    have hab : (a : Euclidean4) = (b : Euclidean4) := by
      apply smul_right_injective Euclidean4 (ne_of_gt
        (mul_pos hr (by linarith [t.property.1]) : 0<r*(1+(t:ℝ))))
      exact add_left_cancel he'
    exact Prod.ext (Subtype.ext hab) rfl
  let j : C(S,PunctureRadialCore.Core d) :=
    PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding
  have hzero (a : S) : collar (a,0) = j a := by
    apply Subtype.ext
    change φ.symm (c+(r*(1+(0:ℝ))) • (a:Euclidean4)) = φ.symm (c+r • (a:Euclidean4))
    norm_num
  have hopen : IsOpen (collar '' {a : S × unitInterval | (a.2:ℝ)<1}) := by
    have hball : ball c R ⊆ φ.target := ball_subset_closedBall.trans hsub
    have hv : IsOpen (φ.symm '' ball c R) :=
      φ.isOpen_image_symm_of_subset_target isOpen_ball hball
    have himage : collar '' {a : S × unitInterval | (a.2:ℝ)<1} =
        Subtype.val ⁻¹' (φ.symm '' ball c R) := by
      ext x
      constructor
      · rintro ⟨⟨a,t⟩,ht,rfl⟩
        change (t:ℝ)<1 at ht
        refine ⟨coord (a,t),?_,rfl⟩
        rw [mem_ball_iff_norm,hnorm,hRr]
        nlinarith
      · rintro ⟨v,hv,hvx⟩
        have hvt : v∈φ.target := hball hv
        have hxs : x.val∈φ.source := hvx ▸ φ.map_target hvt
        have hφx : φ x.val=v := by rw [← hvx,φ.right_inv hvt]
        have hn : r ≤ ‖v-c‖ := by
          by_contra hh
          have hh' : ‖v-c‖<r := lt_of_not_ge hh
          apply x.property
          exact (mem_image_diskInterior_iff hr hsmall (fun _ => rfl)).mpr
            ⟨hxs,by rw [hφx];exact hh'⟩
        have hnpos : 0<‖v-c‖ := hr.trans_le hn
        have hnR : ‖v-c‖<R := mem_ball_iff_norm.mp hv
        let a : S := ⟨‖v-c‖⁻¹ • (v-c),by
          rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity),
            inv_mul_cancel₀ hnpos.ne']⟩
        let t : unitInterval := ⟨‖v-c‖/r-1,by
          constructor
          · have hh : 1≤‖v-c‖/r := (le_div_iff₀ hr).mpr (by simpa using hn)
            linarith
          · have hh : ‖v-c‖/r<2 := (div_lt_iff₀ hr).mpr (by rw [← hRr];exact hnR)
            linarith⟩
        have ht : (t:ℝ)<1 := by
          change ‖v-c‖/r-1<1
          have hh : ‖v-c‖/r<2 := (div_lt_iff₀ hr).mpr (by rw [← hRr];exact hnR)
          linarith
        have hrt : r*(1+(t:ℝ))=‖v-c‖ := by
          change r*(1+(‖v-c‖/r-1))=‖v-c‖
          field_simp
          ring
        have hca : coord (a,t)=v := by
          change c+(r*(1+(t:ℝ))) • (‖v-c‖⁻¹ • (v-c))=v
          rw [hrt,smul_smul,mul_inv_cancel₀ hnpos.ne',one_smul]
          abel
        refine ⟨(a,t),ht,?_⟩
        apply Subtype.ext
        exact (congrArg φ.symm hca).trans hvx
    rw [himage]
    exact hv.preimage continuous_subtype_val
  obtain ⟨e,_,he⟩ := Collar.exists_attachment_homeomorph j
    (ε:=1) (δ:=1) (a:=1/4) (by norm_num) (by norm_num) le_rfl
    collar hcollar.isEmbedding hzero hopen
  refine ⟨d,hd,?_,e,?_⟩
  · have hsmallzero : d (diskCenter 4)=φ.symm c := by simp [d,coe_diskCenter]
    have hbigzero : D (diskCenter 4)=φ.symm c := by rw [hDformula];simp
    exact hsmallzero.trans (hbigzero.symm.trans hDp)
  · intro b
    change e (mappingCylinderProduct j (b,1))=j b
    have hzero' (t : unitInterval) (ht : (t:ℝ)=0) : collar (b,t)=j b :=
      (congrArg (fun t : unitInterval => collar (b,t)) (Subtype.ext ht)).trans (hzero b)
    exact (he (b,1)).trans (hzero' _ (by norm_num))

end Poincare4D.CoreCollarAbsorption
