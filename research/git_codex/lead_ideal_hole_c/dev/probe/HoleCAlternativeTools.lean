import HoleCClassCharts
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient solidTorus levelSet levelTube levelProj norm_snd_le_of_mem_levelTube)

namespace HoleCData
variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
  {e : List Bool} {p : List Step} {lam₁ tol : ℝ}
  {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm] {qc : ↥coreK → Xc} {qm : ↥coreK → Xm}
  {B : HoleCBase P θ e p lam₁ qc qm} (D : HoleCData B tol)

theorem levelSet_unit {t : ℝ} (ht : |t| ≤ 1) : levelSet (levelTube (1/64)) t ⊆ solidTorus 1 := by
  intro q hq
  change max ‖q.2.1‖ ‖q.2.2‖ ≤ 1
  apply max_le
  · rw [Real.norm_eq_abs,hq.2]; exact ht
  · have hh := norm_snd_le_of_mem_levelTube hq.1
    change ‖q.2.2‖ ≤ 1/4+(1:ℝ)/64 at hh
    linarith

namespace FibreChart
variable {D} {y : Xm} (F : D.FibreChart y)
def idx (side : Bool) : D.Idx := ⟨(F.d,side,F.r,F.st),F.r_mem,F.v,F.child_mem⟩

theorem cover (side : Bool) (hl : F.lam ∈ Icc (D.n0 side) (D.n3 side)) :
    ∃ t : ℝ, |t| ≤ 1 ∧ D.window side t=F.lam ∧
      (|t| ≤ 1/2 ↔ F.lam ∈ Icc (D.n1 side) (D.n2 side)) ∧
      B.a ⁻¹' {y} ⊆ D.chart (F.idx side) '' levelSet (levelTube (1/64)) t := by
  obtain ⟨t,ht,heq,hm⟩ := exists_plFun_level (D.nodes side).1 (D.nodes side).2.1 (D.nodes side).2.2.1 hl
  change D.window side t=F.lam at heq
  refine ⟨t,ht,heq,hm,?_⟩
  rw [F.fibre]
  rintro _ ⟨Z,hZ,rfl⟩
  obtain ⟨w,hw,hew⟩ := holeCModel_child_coordinates F.r F.st F.v (F.child Z hZ)
  refine ⟨(w.1,t,w.2),⟨hw,rfl⟩,?_⟩
  rw [D.chart_apply]
  change holeCParam qc e p (D.window side t) (chartFace F.r F.st (holeCFaceLevel e F.d) (w.1,t,w.2)) = _
  rw [heq]
  congr 1
  change ((pathMap F.r (outer F.st w)).1,holeCFaceLevel e F.d,(pathMap F.r (outer F.st w)).2)=Z
  rw [hew,← F.height Z hZ]
end FibreChart

theorem collar_kind (side : Bool) {lam : ℝ} (hl : lam ∈ Icc (D.n0 side) (D.n3 side))
    (hm : lam ∉ Icc (D.n1 side) (D.n2 side)) (hle : lam ≤ lam₁) :
    lam ≤ D.lo ∨ |lam-1| ≤ D.delta := by
  have hn : lam < D.n1 side ∨ D.n2 side < lam := by
    by_cases h : lam < D.n1 side
    · exact Or.inl h
    · right
      by_contra h'
      exact hm ⟨le_of_not_gt h,le_of_not_gt h'⟩
  have hd := D.delta_pos
  cases side <;> simp only [n0,n1,n2,n3,Bool.false_eq_true,↓reduceIte] at hl hn
  · rcases hn with hh | hh
    · exact Or.inl hh.le
    · right; rw [abs_le]; constructor <;> linarith [hl.1,hl.2]
  · rcases hn with hh | hh
    · right; rw [abs_le]; constructor <;> linarith [hl.1,hl.2]
    · exact (not_lt_of_ge hle hh).elim

theorem collar_small (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
    (hF : IsDiskFamily P ρ ε κ W θ) (hp : p ∈ P e) (hqc : IsHoleCQuotient P θ e p qc)
    (i : D.Idx) {lam t : ℝ} (hl : lam ∈ Icc (D.n0 (D.side i)) (D.n3 (D.side i)))
    (hm : lam ∉ Icc (D.n1 (D.side i)) (D.n2 (D.side i))) (hle : lam ≤ lam₁)
    (heq : D.window (D.side i) t=lam)
    {q q' : Ambient} (hq : q ∈ solidTorus 1) (hq' : q' ∈ solidTorus 1)
    (ht : |q.2.1-t| ≤ D.s) (ht' : |q'.2.1-t| ≤ D.s) : dist (D.chart i q) (D.chart i q') < tol := by
  have hu := D.ratio_valid i hq
  have hv := D.ratio_valid i hq'
  have hX := D.facePoint_mem hP hp i hq
  have hY := D.facePoint_mem hP hp i hq'
  have hd : |D.ratio i q-lam| ≤ 2*D.s := by
    have hh := D.window_lip (D.side i) q.2.1 t
    rw [heq] at hh
    exact hh.trans (by linarith)
  have hd' : |D.ratio i q'-lam| ≤ 2*D.s := by
    have hh := D.window_lip (D.side i) q'.2.1 t
    rw [heq] at hh
    exact hh.trans (by linarith)
  rw [D.chart_apply,D.chart_apply]
  rcases D.collar_kind (D.side i) hl hm hle with hh | hh
  · have hsl := D.numerical.2.2.1
    have ha := abs_le.1 hd
    have hb := abs_le.1 hd'
    exact D.apex hne hF hp hqc ⟨hu.1.le,hu.2.1⟩ ⟨hv.1.le,hv.2.1⟩
      (by linarith [ha.2]) (by linarith [hb.2]) hX.1 hY.1 hX.2 hY.2
  · have hδ := D.numerical.2.2.2.1
    have hnear : |D.ratio i q-1| ≤ 2*D.delta := by
      have := abs_sub_le (D.ratio i q) lam 1
      linarith
    have hnear' : |D.ratio i q'-1| ≤ 2*D.delta := by
      have := abs_sub_le (D.ratio i q') lam 1
      linarith
    exact D.face_near ⟨hu.1.le,hu.2.1⟩ ⟨hv.1.le,hv.2.1⟩ hnear hnear' i.2.1
      (D.facePoint_tube i hq) (D.facePoint_tube i hq') hX.1 hY.1 hX.2 hY.2
end HoleCData
end Poincare4D.IdealDesign
