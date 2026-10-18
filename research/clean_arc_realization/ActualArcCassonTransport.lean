import WholeMatchedArc
import StraightArcCassonMove

/-! Actual radius selection inside the constructed two-endpoint arc chart.
The complete longitudinal overshoot and the whole normal disk are controlled
by compactness of the central arc and openness of the actual chart source.
Trace containment is derived, not supplied. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.ActualArcCassonTransport
open Set Metric Topology Function Filter CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def startAxis (w : Plane) : FourSpace := (0,w)
def exitAxis (z : Plane) : FourSpace := (1+(z.re : Plane)*Complex.I,(z.im : Plane))

theorem continuous_startAxis : Continuous startAxis := continuous_const.prodMk continuous_id

theorem continuous_exitAxis : Continuous exitAxis :=
  (continuous_const.add ((Complex.continuous_ofReal.comp Complex.continuous_re).mul continuous_const)).prodMk
    (Complex.continuous_ofReal.comp Complex.continuous_im)

/-- This derives a common whole-disk endpoint matching radius and a smaller
finger radius. It allows the real overshoot `r^2` beyond the exit endpoint. -/
theorem exists_matched_radius_data
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞)
    (haxis : ∀ t ∈ Icc (0 : ℝ) 1,axis t∈D.source)
    (g₀ g₁ : Plane → FourSpace)
    (hstart : (fun w => D (startAxis w))=ᶠ[𝓝 0] g₀)
    (hexit : (fun z => D (exitAxis z))=ᶠ[𝓝 0] g₁) :
    ∃ R : ℝ,0<R ∧ ∃ r : ℝ,0<r ∧ 4*r<R ∧ r<1 ∧
      (∀ w : Plane,‖w‖≤R → startAxis w∈D.source ∧ D (startAxis w)=g₀ w) ∧
      (∀ z : Plane,‖z‖≤R → exitAxis z∈D.source ∧ D (exitAxis z)=g₁ z) ∧
      (∀ s ∈ Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈D.source) := by
  have hzero : startAxis 0∈D.source := by simpa [startAxis,axis] using haxis 0 (by norm_num)
  have hone : exitAxis 0∈D.source := by simpa [exitAxis,axis] using haxis 1 (by norm_num)
  have hs : ∀ᶠ w : Plane in 𝓝 0,startAxis w∈D.source ∧ D (startAxis w)=g₀ w := by
    filter_upwards [continuous_startAxis.continuousAt.preimage_mem_nhds (D.open_source.mem_nhds hzero),hstart] with w hw he
    exact ⟨hw,he⟩
  have he : ∀ᶠ z : Plane in 𝓝 0,exitAxis z∈D.source ∧ D (exitAxis z)=g₁ z := by
    filter_upwards [continuous_exitAxis.continuousAt.preimage_mem_nhds (D.open_source.mem_nhds hone),hexit] with z hz he
    exact ⟨hz,he⟩
  obtain ⟨δ₀,hδ₀,hs₀⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨δ₁,hδ₁,hs₁⟩ := Metric.mem_nhds_iff.mp he
  let R := min δ₀ δ₁/2
  have hR : 0<R := by dsimp [R]; positivity
  have hR₀ : R<δ₀ := (half_lt_self (lt_min hδ₀ hδ₁)).trans_le (min_le_left _ _)
  have hR₁ : R<δ₁ := (half_lt_self (lt_min hδ₀ hδ₁)).trans_le (min_le_right _ _)
  let K : Set FourSpace := axis '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  have hKD : K⊆D.source := by rintro p ⟨t,ht,rfl⟩; exact haxis t ht
  obtain ⟨ε,hε,hsub⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  let r := min (R/8) (min (ε/8) (1/8))
  have hr : 0<r := by dsimp [r]; positivity
  have hrR : r≤R/8 := min_le_left _ _
  have hrε : r≤ε/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁ : r≤1/8 := (min_le_right _ _).trans (min_le_right _ _)
  have h4ε : 4*r≤ε := by linarith
  have hr₂ : r^2≤ε := by nlinarith [sq_nonneg r]
  refine ⟨R,hR,r,hr,by linarith,by linarith,?_,?_,?_⟩
  · intro w hw
    apply hs₀
    simpa [Metric.mem_ball,dist_zero_right] using hw.trans_lt hR₀
  · intro z hz
    apply hs₁
    simpa [Metric.mem_ball,dist_zero_right] using hz.trans_lt hR₁
  · intro s hs w hw
    let q := min s 1
    have hq : q∈Icc (0 : ℝ) 1 := ⟨le_min hs.1 (by norm_num),min_le_right _ _⟩
    have hsq : |s-q|≤r^2 := by
      by_cases h : s≤1
      · simp only [q,min_eq_left h,sub_self,abs_zero]
        exact sq_nonneg r
      · have h' : 1≤s := (lt_of_not_ge h).le
        rw [show q=1 from min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]
        linarith [hs.2]
    apply hsub
    apply mem_cthickening_of_dist_le ((s : Plane),w) (axis q) ε K ⟨q,hq,rfl⟩
    change max (dist (s : Plane) (q : Plane)) (dist w 0)≤ε
    apply max_le
    · simpa [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hsq.trans hr₂
    · simpa only [dist_zero_right] using hw.trans h4ε

/-- The radius data above are obtained from the already proved actual
whole-arc construction, with no trace-containment hypothesis. -/
theorem exists_actual_matched_radius {β f₀ f₁ : Plane → FourSpace}
    (hβ : ContDiff ℝ ∞ β) (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁)
    (hβinj : InjOn (fun t : ℝ => β (t : Plane)) (Icc (0 : ℝ) 1))
    (hβreg : ∀ t ∈ Icc (0 : ℝ) 1,Function.Injective (fderiv ℝ β (t : Plane)))
    (hstart : f₀ 0=β 0) (hf₀reg : Function.Injective (fderiv ℝ f₀ 0))
    (htrans : Disjoint (LinearMap.range (fderiv ℝ β 0).toLinearMap)
      (LinearMap.range (fderiv ℝ f₀ 0).toLinearMap))
    (hexit : fderiv ℝ f₁ 0 Complex.I∉LinearMap.range (fderiv ℝ β 1).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u : Plane)=β (1+(u : Plane)*Complex.I)) :
    ∃ K : Plane ≃L[ℝ] Plane,
      ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
      ∃ R : ℝ,0<R ∧ ∃ r : ℝ,0<r ∧ 4*r<R ∧ r<1 ∧
      (∀ z : Plane,D (z,0)=β z) ∧
      (∀ w : Plane,‖w‖≤R → startAxis w∈D.source ∧ D (startAxis w)=f₀ (K w)) ∧
      (∀ z : Plane,‖z‖≤R → exitAxis z∈D.source ∧ D (exitAxis z)=f₁ z) ∧
      (∀ s ∈ Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈D.source) := by
  obtain ⟨K,n,D,ε,hε,hDb,hDbox,hDs,hDe,hDs',hDe'⟩ :=
    exists_whole_matched_arc hβ hf₀ hf₁ hβinj hβreg hstart hf₀reg htrans hexit hshared
  have haxis : ∀ t∈Icc (0 : ℝ) 1,axis t∈D.source := by
    intro t ht
    have hh := hDbox t ht 0 0 (by simpa using hε.le)
    have hp : (((⟨t,0⟩ : Plane),(0 : Plane)) : FourSpace)=axis t := by
      apply Prod.ext
      · apply Complex.ext <;> rfl
      · rfl
    exact hp ▸ hh
  obtain ⟨R,hR,r,hr,h4r,hr₁,hDsR,hDeR,htrace⟩ :=
    exists_matched_radius_data D haxis (fun w => f₀ (K w)) f₁ hDs' hDe'
  exact ⟨K,D,R,hR,r,hr,h4r,hr₁,hDb,hDsR,hDeR,htrace⟩


open StraightArcCassonMove in
/-- The complete time trace is in the actual source. Outside the small
moving disk the family is stationary in the larger matched starting disk. -/
theorem move_mem_source
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞)
    (R r : ℝ) (hr : 0<r)
    (hstart : ∀ w : Plane,‖w‖≤R → startAxis w∈D.source)
    (htrace : ∀ s∈Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈D.source)
    (t : ℝ) (w : Plane) (hw : ‖w‖≤R) : move r hr t w∈D.source := by
  by_cases hsmall : ‖w‖≤4*r
  · have h := htrace _ (move_height_bounds r hr t w) w hsmall
    exact h
  · rw [move_fixed r hr t (le_of_not_ge hsmall)]
    exact hstart w hw

/-- Actual local family in the original ambient four-space. -/
def actualMove
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞)
    (r : ℝ) (hr : 0<r) (t : ℝ) (w : Plane) : FourSpace :=
  D (StraightArcCassonMove.move r hr t w)

theorem actualMove_smooth_on
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞)
    (R r : ℝ) (hr : 0<r)
    (hstart : ∀ w : Plane,‖w‖≤R → startAxis w∈D.source)
    (htrace : ∀ s∈Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈D.source) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => actualMove D r hr p.1 p.2)
      (Set.univ ×ˢ Metric.ball (0 : Plane) R) := by
  exact D.contMDiffOn.contDiffOn.comp (StraightArcCassonMove.contDiff_move r hr).contDiffOn
    (fun p hp => move_mem_source D R r hr hstart htrace p.1 p.2 (by
      have hn : ‖p.2‖<R := by simpa [Metric.mem_ball] using hp.2
      exact hn.le))

theorem move_isDiffImmersionAt (r : ℝ) (hr : 0<r) (t : ℝ) (z : Plane) :
    IsDiffImmersionAt 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) (StraightArcCassonMove.move r hr t) z := by
  apply IsDiffImmersionAt.of_injective_of_finiteDimensional
  rw [mfderiv_eq_fderiv]
  exact (NormedSpace.fromTangentSpace (StraightArcCassonMove.move r hr t z)).symm.injective.comp
    ((StraightArcCassonMove.move_immersion r hr t z).comp (NormedSpace.fromTangentSpace z).injective)

theorem actualMove_isDiffImmersionAt
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞)
    (R r : ℝ) (hr : 0<r)
    (hstart : ∀ w : Plane,‖w‖≤R → startAxis w∈D.source)
    (htrace : ∀ s∈Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈D.source)
    (t : ℝ) (z : Plane) (hz : ‖z‖≤R) :
    IsDiffImmersionAt 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) (actualMove D r hr t) z :=
  (move_isDiffImmersionAt r hr t z).comp_isLocalDiffeomorphAt_right
    (D.isLocalDiffeomorphAt _ _ _ (move_mem_source D R r hr hstart htrace t z hz)) (by simp)

/-- A real source-coordinate neighborhood may also be prescribed. It only
shrinks the derived radii; it does not impose trace containment. -/
theorem exists_matched_radius_in_open
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞)
    (haxis : ∀ t∈Icc (0 : ℝ) 1,axis t∈D.source)
    (g₀ g₁ : Plane → FourSpace)
    (hstart : (fun w => D (startAxis w))=ᶠ[𝓝 0] g₀)
    (hexit : (fun z => D (exitAxis z))=ᶠ[𝓝 0] g₁)
    (O : Set Plane) (hO : IsOpen O) (hO₀ : (0 : Plane)∈O) :
    ∃ R : ℝ,0<R ∧ ∃ r : ℝ,0<r ∧ 4*r<R ∧ r<1 ∧
      Metric.closedBall (0 : Plane) R⊆O ∧
      (∀ w : Plane,‖w‖≤R → startAxis w∈D.source ∧ D (startAxis w)=g₀ w) ∧
      (∀ z : Plane,‖z‖≤R → exitAxis z∈D.source ∧ D (exitAxis z)=g₁ z) ∧
      (∀ s∈Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈D.source) := by
  obtain ⟨R,hR,r,hr,h4r,hr₁,hDs,hDe,htrace⟩ := exists_matched_radius_data D haxis g₀ g₁ hstart hexit
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hO₀)
  let R' := min R δ/2
  have hR' : 0<R' := by dsimp [R']; positivity
  have hR'R : R'≤R := (half_le_self (le_of_lt (lt_min hR hδ))).trans (min_le_left _ _)
  have hR'δ : R'<δ := (half_lt_self (lt_min hR hδ)).trans_le (min_le_right _ _)
  let r' := min (r/2) (R'/8)
  have hr' : 0<r' := by dsimp [r']; positivity
  have hr'r : r'≤r := (min_le_left _ _).trans (half_le_self hr.le)
  have hr'R : r'≤R'/8 := min_le_right _ _
  refine ⟨R',hR',r',hr',by linarith,hr'r.trans_lt hr₁,?_,?_,?_,?_⟩
  · intro w hw
    apply hδsub
    simpa [Metric.mem_ball,dist_zero_right] using
      (show ‖w‖<δ from (by simpa using hw : ‖w‖≤R').trans_lt hR'δ)
  · intro w hw; exact hDs w (hw.trans hR'R)
  · intro z hz; exact hDe z (hz.trans hR'R)
  · intro s hs w hw
    apply htrace s ⟨hs.1,?_⟩ w (hw.trans (by linarith))
    nlinarith [hs.2]

section WholeSource
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [T2Space N]
  [ChartedSpace H N] {I : ModelWithCorners ℝ Plane H}

/-- Actual restriction of the given source chart to a coordinate ball. -/
def sourcePatch (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞) (R : ℝ) :
    PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞ where
  toFun := a
  invFun := a.symm
  source := a.source ∩ a ⁻¹' Metric.ball 0 R
  target := a.target ∩ Metric.ball 0 R
  map_source' x hx := ⟨a.map_source hx.1,hx.2⟩
  map_target' z hz := ⟨a.map_target hz.1,by
    change a (a.symm z)∈Metric.ball 0 R
    exact (a.right_inv hz.1).symm ▸ hz.2⟩
  left_inv' x hx := a.left_inv hx.1
  right_inv' z hz := a.right_inv hz.1
  open_source := a.contMDiffOn.continuousOn.isOpen_inter_preimage a.open_source isOpen_ball
  open_target := a.open_target.inter isOpen_ball
  contMDiffOn_toFun := a.contMDiffOn.mono inter_subset_left
  contMDiffOn_invFun := a.symm.contMDiffOn.mono inter_subset_left

/-- Whole-source gluing, with the complete trace containment proved from the
actual endpoint chart. The input chart `a₀` is the genuine original source
parametrization; its literal original-sheet formula is retained. -/
theorem exists_whole_arc_family
    (a₀ : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞) (ha₀ : (0 : Plane)∈a₀.target)
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞)
    (haxis : ∀ t∈Icc (0 : ℝ) 1,axis t∈D.source)
    (f : N → FourSpace) (hf : ContMDiff I 𝓘(ℝ,FourSpace) ∞ f)
    (himm : ∀ x,IsDiffImmersionAt I 𝓘(ℝ,FourSpace) f x)
    (g₀ g₁ : Plane → FourSpace)
    (hchart : ∀ x∈a₀.source,f x=g₀ (a₀ x))
    (hstart : (fun w => D (startAxis w))=ᶠ[𝓝 0] g₀)
    (hexit : (fun z => D (exitAxis z))=ᶠ[𝓝 0] g₁) :
    ∃ R : ℝ,0<R ∧ ∃ r : ℝ,∃ hr : 0<r,4*r<R ∧
      ∃ K : Set N,IsCompact K ∧ K⊆(sourcePatch a₀ R).source ∧
      ∃ G : ℝ → N → FourSpace,
        ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,FourSpace) ∞ (fun p : ℝ × N => G p.1 p.2) ∧
        (∀ t x,IsDiffImmersionAt I 𝓘(ℝ,FourSpace) (G t) x) ∧
        (∀ x,G 0 x=f x) ∧ (∀ t x,x∉K → G t x=f x) ∧
        (∀ t x,x∈(sourcePatch a₀ R).source → G t x=actualMove D r hr t (a₀ x)) ∧
        (∀ w : Plane,‖w‖≤R → startAxis w∈D.source ∧ D (startAxis w)=g₀ w) ∧
        (∀ z : Plane,‖z‖≤R → exitAxis z∈D.source ∧ D (exitAxis z)=g₁ z) ∧
        (∀ s∈Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈D.source) := by
  obtain ⟨R,hR,r,hr,h4r,hr₁,hRa,hDs,hDe,htrace⟩ :=
    exists_matched_radius_in_open D haxis g₀ g₁ hstart hexit a₀.target a₀.open_target ha₀
  let a := sourcePatch a₀ R
  have hatarget : Metric.closedBall (0 : Plane) (4*r)⊆a.target := by
    intro z hz
    have hn : ‖z‖≤4*r := by simpa using hz
    exact ⟨hRa (by simpa using hn.trans h4r.le),by simpa [Metric.mem_ball] using hn.trans_lt h4r⟩
  let K := a.symm '' Metric.closedBall (0 : Plane) (4*r)
  have hK : IsCompact K := (isCompact_closedBall (0 : Plane) (4*r)).image_of_continuousOn
    (a.symm.contMDiffOn.continuousOn.mono hatarget)
  have hKa : K⊆a.source := by
    rintro x ⟨z,hz,rfl⟩
    exact a.map_target (hatarget hz)
  have hnorm (x : N) (hx : x∈a.source) : ‖a x‖≤R := by
    have hn : ‖a₀ x‖<R := by simpa [Metric.mem_ball] using hx.2
    exact hn.le
  have hmatch (x : N) (hx : x∈a.source) : D (startAxis (a x))=f x := by
    exact (hDs (a x) (hnorm x hx)).2.trans (hchart x hx.1).symm
  have hfc : MapsTo f a.source D.target := by
    intro x hx
    rw [← hmatch x hx]
    exact D.map_source (hDs (a x) (hnorm x hx)).1
  have hmap (t : ℝ) (x : N) (hx : x∈a.source) : StraightArcCassonMove.move r hr t (a x)∈D.source :=
    move_mem_source D R r hr (fun w hw => (hDs w hw).1) htrace t (a x)
      (hnorm x hx)
  have hzero (x : N) (hx : x∈a.source) : startAxis (a x)=D.symm (f x) := by
    rw [← hmatch x hx]
    exact (D.left_inv (hDs (a x) (hnorm x hx)).1).symm
  have hfix (t : ℝ) (x : N) (hx : x∈a.source) (hxK : x∉K) :
      StraightArcCassonMove.move r hr t (a x)=D.symm (f x) := by
    have hn : 4*r≤‖a x‖ := by
      apply le_of_not_gt
      intro hh
      exact hxK ⟨a x,by simpa using hh.le,a.left_inv hx⟩
    rw [StraightArcCassonMove.move_fixed r hr t hn]
    exact hzero x hx
  obtain ⟨G,hG,hGi,hG0,hGfix,hGlocal⟩ :=
    ChartImmersionMove.exists_whole_immersion_family a D.symm f hf himm
      (StraightArcCassonMove.move r hr) (StraightArcCassonMove.contDiff_move r hr)
      (fun t z _ => move_isDiffImmersionAt r hr t z) hK.isClosed hKa hfc hmap
      (fun x hx => (StraightArcCassonMove.move_initial r hr (a x)).trans (hzero x hx)) hfix
  exact ⟨R,hR,r,hr,h4r,K,hK,hKa,G,hG,hGi,hG0,hGfix,hGlocal,hDs,hDe,htrace⟩

/-- The actual linear source-coordinate correction constructed by the
transverse starting-sheet theorem. This changes coordinates, not the given
whole-source immersion. -/
def reparamSource (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (K : Plane ≃L[ℝ] Plane) : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞ :=
  a.trans K.symm.toDiffeomorph.toPartialDiffeomorph

omit [T2Space N] in
@[simp] theorem reparamSource_apply
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (K : Plane ≃L[ℝ] Plane) (x : N) : reparamSource a K x=K.symm (a x) := rfl

omit [T2Space N] in
theorem reparamSource_source
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (K : Plane ≃L[ℝ] Plane) : (reparamSource a K).source=a.source := by
  ext x
  change (x∈a.source ∧ a x∈(Set.univ : Set Plane)) ↔ x∈a.source
  simp

omit [T2Space N] in
theorem zero_mem_reparamSource_target
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (K : Plane ≃L[ℝ] Plane) (ha : (0 : Plane)∈a.target) :
    (0 : Plane)∈(reparamSource a K).target := by
  have hp : a.symm 0∈(reparamSource a K).source := by
    rw [reparamSource_source]
    exact a.map_target ha
  have h := (reparamSource a K).map_source hp
  have he : reparamSource a K (a.symm 0)=0 := by
    change K.symm (a (a.symm 0))=0
    exact (congrArg K.symm (a.right_inv ha)).trans (map_zero _)
  exact he ▸ h

/-- Actual whole-source regular finger family. The whole-arc chart, its
linear source correction, its common endpoint radius and its complete time
trace are all obtained by the preceding constructions. In particular neither
an ambient matching chart nor trace containment is assumed. The geometric
hypotheses are the genuine smooth auxiliary surface, clean embedded arc,
transverse start sheet, and the shared exit boundary germ. -/
theorem exists_actual_whole_arc_family
    {β f₀ f₁ : Plane → FourSpace}
    (hβ : ContDiff ℝ ∞ β) (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁)
    (hβinj : InjOn (fun t : ℝ => β (t : Plane)) (Icc (0 : ℝ) 1))
    (hβreg : ∀ t∈Icc (0 : ℝ) 1,Function.Injective (fderiv ℝ β (t : Plane)))
    (hstart : f₀ 0=β 0) (hf₀reg : Function.Injective (fderiv ℝ f₀ 0))
    (htrans : Disjoint (LinearMap.range (fderiv ℝ β 0).toLinearMap)
      (LinearMap.range (fderiv ℝ f₀ 0).toLinearMap))
    (hexit : fderiv ℝ f₁ 0 Complex.I∉LinearMap.range (fderiv ℝ β 1).toLinearMap)
    (hshared : ∀ᶠ u : ℝ in 𝓝 0,f₁ (u : Plane)=β (1+(u : Plane)*Complex.I))
    (a₀ : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞) (ha₀ : (0 : Plane)∈a₀.target)
    (f : N → FourSpace) (hf : ContMDiff I 𝓘(ℝ,FourSpace) ∞ f)
    (himm : ∀ x,IsDiffImmersionAt I 𝓘(ℝ,FourSpace) f x)
    (hchart : ∀ x∈a₀.source,f x=f₀ (a₀ x)) :
    ∃ L : Plane ≃L[ℝ] Plane,
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
    ∃ R : ℝ,0<R ∧ ∃ r : ℝ,∃ hr : 0<r,4*r<R ∧
    (∀ z : Plane,D (z,0)=β z) ∧
    (∀ w : Plane,‖w‖≤R → startAxis w∈D.source ∧ D (startAxis w)=f₀ (L w)) ∧
    (∀ z : Plane,‖z‖≤R → exitAxis z∈D.source ∧ D (exitAxis z)=f₁ z) ∧
    (∀ s∈Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈D.source) ∧
    ∃ K : Set N,IsCompact K ∧ K⊆(sourcePatch (reparamSource a₀ L) R).source ∧
    ∃ G : ℝ → N → FourSpace,
      ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,FourSpace) ∞ (fun p : ℝ × N => G p.1 p.2) ∧
      (∀ t x,IsDiffImmersionAt I 𝓘(ℝ,FourSpace) (G t) x) ∧
      (∀ x,G 0 x=f x) ∧ (∀ t x,x∉K → G t x=f x) ∧
      (∀ t x,x∈(sourcePatch (reparamSource a₀ L) R).source →
        G t x=actualMove D r hr t (L.symm (a₀ x))) := by
  obtain ⟨L,n,D,ε,hε,hDb,hDbox,hDs,hDe,hDs',hDe'⟩ :=
    exists_whole_matched_arc hβ hf₀ hf₁ hβinj hβreg hstart hf₀reg htrans hexit hshared
  have haxis : ∀ t∈Icc (0 : ℝ) 1,axis t∈D.source := by
    intro t ht
    have hh := hDbox t ht 0 0 (by simpa using hε.le)
    have he : (((⟨t,0⟩ : Plane),(0 : Plane)) : FourSpace)=axis t := by
      apply Prod.ext
      · apply Complex.ext <;> rfl
      · rfl
    exact he ▸ hh
  let a := reparamSource a₀ L
  have ha : (0 : Plane)∈a.target := zero_mem_reparamSource_target a₀ L ha₀
  have hca : ∀ x∈a.source,f x=f₀ (L (a x)) := by
    intro x hx
    have hx₀ : x∈a₀.source := by rwa [reparamSource_source] at hx
    rw [hchart x hx₀]
    change f₀ (a₀ x)=f₀ (L (L.symm (a₀ x)))
    rw [L.apply_symm_apply]
  obtain ⟨R,hR,r,hr,h4r,K,hK,hKa,G,hG,hGi,hG0,hGfix,hGlocal,hstartD,hexitD,htrace⟩ :=
    exists_whole_arc_family a ha D haxis f hf himm (fun w => f₀ (L w)) f₁ hca hDs' hDe'
  exact ⟨L,D,R,hR,r,hr,h4r,hDb,hstartD,hexitD,htrace,K,hK,hKa,G,hG,hGi,hG0,hGfix,hGlocal⟩

end WholeSource
end Poincare4D.CoreReembedding.ActualArcCassonTransport
