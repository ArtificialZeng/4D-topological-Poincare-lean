import Poincare4D.FiniteKinkQuotient
import Poincare4D.CorridorEmbeddings

/-! Direct translations of the old generator corridor into every actual
finite-kink block. No compression or port permutation is used. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkGeneratorTubes
open Set Metric Topology Function GlobalSelfPlumbing
open TwoKinkGeneratorTubes (corridor isOpen_corridor old_not_mem_hole)
variable {n:ℕ}

def blockCenter (k : Fin n) : Plane := ((4*(k:ℝ):ℝ):Plane)
def translation (k : Fin n) : Plane≃ₜPlane := Homeomorph.addLeft (blockCenter k)

theorem center_formula (k : Fin n) (b : Bool) :
    blockCenter k+GlobalSelfPlumbing.center b=FiniteKinkPorts.center (k,b) := by
  cases b <;> simp [blockCenter,GlobalSelfPlumbing.center,FiniteKinkPorts.center,
    FiniteKinkPorts.centerReal,Complex.ofReal_add]

theorem translation_hole (k : Fin n) (b : Bool) (z : Plane) :
    translation k (GlobalSelfPlumbing.center b+z)=FiniteKinkPorts.center (k,b)+z := by
  change blockCenter k+(GlobalSelfPlumbing.center b+z)=_
  rw [←add_assoc,center_formula]

theorem translation_mem_same_hole_iff (k : Fin n) (b : Bool) (z : Plane) :
    translation k z∈ball (FiniteKinkPorts.center (k,b)) portRadius ↔
      z∈ball (GlobalSelfPlumbing.center b) portRadius := by
  change dist (blockCenter k+z) (FiniteKinkPorts.center (k,b))<portRadius ↔ _
  rw [←center_formula,dist_add_left]
  rfl

theorem translation_re (k : Fin n) (z : Plane) :
    (translation k z).re=4*(k:ℝ)+z.re := rfl

theorem translation_im (k : Fin n) (z : Plane) : (translation k z).im=z.im := by
  change (blockCenter k+z).im=z.im
  simp [blockCenter]

theorem translation_other_hole (k j : Fin n) (b : Bool) (hkj : k≠j) {z : Plane}
    (hz : z∈corridor) : translation k z∉ball (FiniteKinkPorts.center (j,b)) portRadius := by
  intro h
  have hd : |(translation k z-FiniteKinkPorts.center (j,b)).re|<portRadius :=
    (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using mem_ball.mp h)
  have hs:=abs_lt.mp hz.1
  have hh:=abs_lt.mp hd
  rw [Complex.sub_re,translation_re] at hh
  have hval : k.val≠j.val := fun he=>hkj (Fin.ext he)
  rcases lt_or_gt_of_ne hval with hlt|hgt
  · have hg : (k:ℝ)+1≤(j:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    cases b <;> norm_num [FiniteKinkPorts.center,FiniteKinkPorts.centerReal,portRadius] at hh <;> linarith
  · have hg : (j:ℝ)+1≤(k:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    cases b <;> norm_num [FiniteKinkPorts.center,FiniteKinkPorts.centerReal,portRadius] at hh <;> linarith

theorem translation_norm_lt_outer (k : Fin n) {z : Plane} (hz : z∈corridor) :
    ‖translation k z‖<FiniteKinkPorts.outerRadius n := by
  have hnorm : ‖blockCenter k‖=4*(k:ℝ) := by
    rw [blockCenter,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg k.val)
  have ht:=norm_add_le (blockCenter k) z
  rw [hnorm] at ht
  have hn:=Complex.norm_le_abs_re_add_abs_im z
  have hk : (k:ℝ)≤(n:ℝ) := by exact_mod_cast k.isLt.le
  change ‖blockCenter k+z‖<FiniteKinkPorts.outerRadius n
  dsimp [FiniteKinkPorts.outerRadius]
  linarith [hz.1,hz.2]

theorem translation_mem_base (k : Fin n) {z : Plane}
    (hz : z∈GlobalSelfPlumbing.outsideBase) (hc : z∈corridor) :
    translation k z∈FiniteKinkPorts.outsideBase n := by
  refine ⟨mem_closedBall_zero_iff.mpr (translation_norm_lt_outer k hc).le,?_⟩
  intro h
  obtain ⟨⟨j,b⟩,hb⟩:=mem_iUnion.mp h
  by_cases hkj:k=j
  · subst j
    exact old_not_mem_hole b hz ((translation_mem_same_hole_iff k b z).mp hb)
  · exact translation_other_hole k j b hkj hc hb

/-- Complete corridor images for distinct indices are disjoint. -/
theorem disjoint_translated_corridors (n:ℕ) :
    Pairwise (fun k j : Fin n=>Disjoint (translation k '' corridor) (translation j '' corridor)) := by
  intro k j hkj
  rw [disjoint_left]
  rintro p ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have hh:=congrArg Complex.re he
  rw [translation_re,translation_re] at hh
  have hs:=abs_lt.mp hz.1
  have ht:=abs_lt.mp hw.1
  have hval : k.val≠j.val := fun he=>hkj (Fin.ext he)
  rcases lt_or_gt_of_ne hval with hlt|hgt
  · have hg : (k:ℝ)+1≤(j:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith
  · have hg : (j:ℝ)+1≤(k:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    linarith

end Poincare4D.FiniteKinkGeneratorTubes
