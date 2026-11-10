import HoleCAlternativeTools
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient solidTorus levelSet levelTube)

namespace HoleCData
variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
  {e : List Bool} {p : List Step} {lam₁ tol : ℝ}
  {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm] {qc : ↥coreK → Xc} {qm : ↥coreK → Xm}
  {B : HoleCBase P θ e p lam₁ qc qm} (D : HoleCData B tol)

def FirstAlternative (y : Xm) : Prop := ∃ i : D.Idx, ∃ t : ℝ, |t| ≤ 1/2 ∧
  B.a ⁻¹' {y} ⊆ D.chart i '' levelSet (levelTube (1/64)) t

def SecondAlternative (y : Xm) : Prop := ∃ i : D.Idx, ∃ S : Set Ambient, S ⊆ solidTorus 1 ∧
  B.a ⁻¹' {y} ⊆ D.chart i '' S ∧ ∀ q ∈ solidTorus 1, ∀ q' ∈ solidTorus 1,
    (∃ z ∈ S, |q.2.1-z.2.1| ≤ D.s) → (∃ z ∈ S, |q'.2.1-z.2.1| ≤ D.s) → dist (D.chart i q) (D.chart i q') < tol

def ThirdAlternative (y : Xm) : Prop :=
  (∀ i : D.Idx, Disjoint (B.a ⁻¹' {y}) (D.chart i '' solidTorus 1)) ∧
    ∀ z ∈ B.a ⁻¹' {y}, ∀ z' ∈ B.a ⁻¹' {y}, dist z z' < tol

theorem fibre_alternatives (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
    (hF : IsDiskFamily P ρ ε κ W θ) (hp : p ∈ P e)
    (hqc : IsHoleCQuotient P θ e p qc) (hqm : IsHoleModQuotient P θ e p lam₁ qm)
    {y : Xm} (hy : (B.a ⁻¹' {y}).Nontrivial) :
    D.FirstAlternative y ∨ D.SecondAlternative y ∨ D.ThirdAlternative y := by
  obtain ⟨F⟩ := D.exists_fibreChart hP hp hqc hqm hy
  have hwindow : ∀ side : Bool, F.lam ∈ Icc (D.n0 side) (D.n3 side) →
      D.FirstAlternative y ∨ D.SecondAlternative y := by
    intro side hfull
    obtain ⟨t,ht,heq,hm,hcover⟩ := F.cover side hfull
    by_cases hmid : F.lam ∈ Icc (D.n1 side) (D.n2 side)
    · exact Or.inl ⟨F.idx side,t,hm.2 hmid,hcover⟩
    · right
      let S : Set Ambient := {z | z ∈ solidTorus 1 ∧ z.2.1=t}
      refine ⟨F.idx side,S,(fun z hz => hz.1),?_,?_⟩
      · intro z hz
        obtain ⟨q,hq,hqz⟩ := hcover hz
        exact ⟨q,⟨levelSet_unit ht hq,hq.2⟩,hqz⟩
      · intro q hq q' hq' hh hh'
        obtain ⟨z,hz,hzt⟩ := hh
        obtain ⟨z',hz',hzt'⟩ := hh'
        rw [hz.2] at hzt
        rw [hz'.2] at hzt'
        exact D.collar_small hP hne hF hp hqc (F.idx side) hfull hmid F.lam_le heq hq hq' hzt hzt'
  by_cases hw : ∃ side : Bool, F.lam ∈ Icc (D.n0 side) (D.n3 side)
  · obtain ⟨side,hs⟩ := hw
    rcases hwindow side hs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right; right
    constructor
    · intro i
      rw [Set.disjoint_left]
      rintro z hz ⟨q,hq,heq⟩
      rw [F.fibre] at hz
      obtain ⟨Z,hZ,rfl⟩ := hz
      have hv := D.ratio_valid i hq
      have hX := D.facePoint_mem hP hp i hq
      have hparam : F.lam=D.ratio i q := (holeCParam_inj hP qc hqc B.r_lt.le B.L_lt.le
        F.lam_pos (F.lam_le.trans B.lam_lt.le) hv.1 hv.2.1 (F.face Z hZ) hX.1 (F.norm Z hZ) hX.2
        (B.param_singleton hP F.lam_pos (F.lam_le.trans B.lam_lt.le) F.lam_ne (F.face Z hZ) (F.norm Z hZ))
        (B.param_core ⟨hv.1.le,hv.2.1⟩ hX.1 hX.2) (heq.symm.trans (D.chart_apply i q))).1
      apply hw
      exact ⟨D.side i,hparam ▸ D.ratio_mem i hq⟩
    · intro z hz z' hz'
      rw [F.fibre] at hz hz'
      obtain ⟨Z,hZ,rfl⟩ := hz
      obtain ⟨Z',hZ',rfl⟩ := hz'
      have hclose : F.lam < D.lo/2 ∨ |F.lam-1| ≤ D.delta/2 := by
        by_cases hs : F.lam < D.lo/2
        · exact Or.inl hs
        · right
          have hn0 : ¬ F.lam ∈ Icc (D.lo/2) (1-D.delta/2) := by
            intro hh; exact hw ⟨false,hh⟩
          have hn1 : ¬ F.lam ∈ Icc (1+D.delta/2) (lam₁+D.gamma) := by
            intro hh; exact hw ⟨true,hh⟩
          have hlow : 1-D.delta/2 < F.lam := by
            by_contra hh
            exact hn0 ⟨le_of_not_gt hs,le_of_not_gt hh⟩
          have hhigh : F.lam < 1+D.delta/2 := by
            by_contra hh
            exact hn1 ⟨le_of_not_gt hh,by have := D.gamma_pos; have := F.lam_le; linarith⟩
          rw [abs_le]
          constructor <;> linarith
      have hlu : F.lam ∈ Icc 0 B.L := ⟨F.lam_pos.le,F.lam_le.trans B.lam_lt.le⟩
      rcases hclose with hl | hl
      · apply D.apex hne hF hp hqc hlu hlu (by have := D.lo_pos; linarith) (by have := D.lo_pos; linarith)
          (F.face Z hZ) (F.face Z' hZ') (F.norm Z hZ) (F.norm Z' hZ')
      · have hnear : |F.lam-1| ≤ 2*D.delta := by have := D.delta_pos; linarith
        have eZ : ((Z.1,holeCFaceLevel e F.d,Z.2.2) : Ambient)=Z := by rw [← F.height Z hZ]
        have eZ' : ((Z'.1,holeCFaceLevel e F.d,Z'.2.2) : Ambient)=Z' := by rw [← F.height Z' hZ']
        have hx := tube_append_subset F.r (F.st::F.v) (F.child Z hZ)
        have hx' := tube_append_subset F.r (F.st::F.v) (F.child Z' hZ')
        have hh := D.face_near hlu hlu hnear hnear F.r_mem hx hx'
          (eZ.symm ▸ F.face Z hZ) (eZ'.symm ▸ F.face Z' hZ') (F.norm Z hZ) (F.norm Z' hZ')
        simpa only [eZ,eZ'] using hh
end HoleCData
end Poincare4D.IdealDesign
