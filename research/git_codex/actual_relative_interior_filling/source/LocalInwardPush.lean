import CompactInwardBump

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.ActualRelativeInteriorFilling
open ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace HFour X] [IsManifold JFour ∞ X]

/-- A compactly supported native-chart push, glued through the zero-bump
region. It never creates a new boundary hit: any remaining hit is unchanged. -/
theorem localInwardPushTarget_holds : localInwardPushTarget := by
  intro X _ _ _ _ e f K P hf hK hP hKe hKP
  obtain ⟨b,ε,hε,hb,hBc,hBeP,hbK,hb1,hbt⟩ :=
    exists_buffered_inward_bump e f K P hf hK hP hKe hKP
  let B := tsupport b
  let A : Set (unitInterval × ℂ) := {p | b p.2≠0}
  let amount := pushAmount b hb ε hε.le
  let g : unitInterval × ℂ→X := fun p=>e.symm (inward (e (f p.2)) (amount p))
  let H : unitInterval × ℂ→X := fun p=>if b p.2≠0 then g p else f p.2
  have hAo : IsOpen A := isOpen_ne_fun (b.continuous.comp continuous_snd) continuous_const
  have hclB : closure A⊆Prod.snd⁻¹'B := by
    apply closure_minimal
    · intro p hp
      exact subset_closure hp
    · exact (isClosed_tsupport b).preimage continuous_snd
  have hsource : ∀ p∈closure A, f p.2∈e.source :=
    fun p hp=>(hBeP (hclB hp)).1
  have htarget : ∀ p∈closure A, inward (e (f p.2)) (amount p)∈e.target :=
    fun p hp=>hbt p.1 p.2 (hclB hp)
  have hgc : ContinuousOn g (closure A) := by
    apply e.symm.contMDiffOn.continuousOn.comp
    · exact continuous_inward.continuousOn.comp
        ((e.contMDiffOn.continuousOn.comp
          (hf.comp continuous_snd).continuousOn hsource).prodMk
          (continuous_pushAmount b hb ε hε.le).continuousOn) (mapsTo_univ _ _)
    · exact htarget
  have hfront : ∀ p∈frontier A, g p=f p.2 := by
    intro p hp
    have hz : b p.2=0 := by
      by_contra hn
      exact hp.2 (hAo.interior_eq.symm ▸ hn)
    have hsz := hsource p hp.1
    change e.symm (inward (e (f p.2)) (amount p))=f p.2
    have hs : amount p=0 := by
      apply Subtype.ext
      simp [amount,pushAmount,hz]
    rw [hs,inward_zero]
    exact e.left_inv hsz
  have hH : Continuous H := continuous_if hfront hgc (hf.comp continuous_snd).continuousOn
  have hzero : ∀ t z, b z=0 → H (t,z)=f z := by
    intro t z hz
    simp [H,hz]
  have hstart : ∀ z, H (0,z)=f z := by
    intro z
    by_cases hz : b z=0
    · exact hzero 0 z hz
    · have hsz := (hBeP (show z∈B from subset_closure hz)).1
      simp only [H,if_pos hz,g]
      have hs : amount (0,z)=0 := by
        apply Subtype.ext
        simp [amount,pushAmount]
      rw [hs,inward_zero]
      exact e.left_inv hsz
  let d : ℂ→X := fun z=>H (1,z)
  have hd : Continuous d := hH.comp (continuous_const.prodMk continuous_id)
  have hpositive : ∀ z, b z≠0 → JFour.IsInteriorPoint (d z) := by
    intro z hz
    have hzB : z∈B := subset_closure hz
    have hpos : 0<(amount (1,z) : ℝ) := by
      change 0<(1:unitInterval).val*ε*b z
      simpa using mul_pos hε (lt_of_le_of_ne (hb z) (Ne.symm hz))
    change JFour.IsInteriorPoint (H (1,z))
    simp only [H,if_pos hz,g]
    exact inverse_chart_interior e _ (hbt 1 z hzB) (inward_interior _ _ hpos)
  have heq : ∀ z, z∉B → d z=f z := by
    intro z hz
    apply hzero 1 z
    by_contra hn
    exact hz (subset_closure hn)
  refine ⟨d,⟨hd,B,hBc,fun z hz=>(hBeP hz).2,?_,⟨H,hH⟩,
    fun z=>⟨hstart z,rfl⟩,?_⟩,?_,?_⟩
  · intro z hz
    filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hz] with w hw
    exact heq w hw
  · intro t z hz
    apply hzero t z
    by_contra hn
    have hzB : z∈B := subset_closure hn
    exact hz (hBeP hzB).2
  · intro z hz
    apply hpositive z
    rw [hbK hz]
    norm_num
  · intro z hz
    apply hzero 1 z
    by_contra hn
    exact hz (hpositive z hn)

end Poincare4D.ActualRelativeInteriorFilling
