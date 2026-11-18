import H1I3StrictLowerPaths
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I3Middle

abbrev I := unitInterval

/-- A convex coordinate neighborhood with the actual linear chart read. -/
structure ConvexWindow (M : Type) [TopologicalSpace M] (G : Set M) where
  region : Set M
  open_region : IsOpen region
  subset : region ⊆ G
  blend : I × (M × M) → M
  continuous_blend : ContinuousOn blend (univ ×ˢ (region ×ˢ region))
  blend_mem : ∀ u x y, x ∈ region → y ∈ region → blend (u,x,y) ∈ region
  zero : ∀ x y, x ∈ region → y ∈ region → blend (0,x,y) = x
  one : ∀ x y, x ∈ region → y ∈ region → blend (1,x,y) = y
  diag : ∀ u x, x ∈ region → blend (u,x,x) = x
  model : Type
  normed : NormedAddCommGroup model
  realSpace : letI := normed; NormedSpace ℝ model
  coords : letI := normed; OpenPartialHomeomorph M model
  center : model
  radius : ℝ
  radius_pos : 0 < radius
  region_eq : letI := normed; region = coords.source ∩ coords ⁻¹' ball center radius
  ball_target : letI := normed; ball center radius ⊆ coords.target
  blend_eq : letI := normed; letI := realSpace
    ∀ z : I × (M × M), blend z =
      coords.symm (AffineMap.lineMap (coords z.2.1) (coords z.2.2) (z.1 : ℝ))

variable {M : Type} [TopologicalSpace M] {G : Set M}

theorem convex_window_from_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph M E) (hG : IsOpen G) {x : M} (hx : x ∈ G)
    (hs : x ∈ e.source) : ∃ W : ConvexWindow M G, x ∈ W.region := by
  let T := e.target ∩ e.symm ⁻¹' G
  have hT : IsOpen T := e.symm.continuousOn.isOpen_inter_preimage e.open_target hG
  have ht : e x ∈ T := ⟨e.map_source hs,by
    change e.symm (e x) ∈ G
    rw [e.left_inv hs]
    exact hx⟩
  obtain ⟨r,hr,hrT⟩ := Metric.isOpen_iff.mp hT (e x) ht
  let B := ball (e x) r
  let V := e.source ∩ e ⁻¹' B
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hVG : V ⊆ G := by
    intro y hy
    have h : e.symm (e y) ∈ G := (hrT hy.2).2
    simpa only [e.left_inv hy.1] using h
  have hInv (z : E) (hz : z ∈ B) : e.symm z ∈ V :=
    ⟨e.map_target (hrT hz).1,by
      change e (e.symm z) ∈ B
      rw [e.right_inv (hrT hz).1]
      exact hz⟩
  let S : Set (I × (M × M)) := univ ×ˢ (V ×ˢ V)
  let f : I × (M × M) → E := fun z =>
    AffineMap.lineMap (e z.2.1) (e z.2.2) (z.1 : ℝ)
  have hfB : MapsTo f S B := fun z hz =>
    (convex_ball (e x) r).lineMap_mem hz.2.1.2 hz.2.2.2 z.1.property
  have h₁ : ContinuousOn (fun z : I × (M × M) => e z.2.1) S :=
    e.continuousOn.comp continuous_snd.fst.continuousOn (fun _ hz => hz.2.1.1)
  have h₂ : ContinuousOn (fun z : I × (M × M) => e z.2.2) S :=
    e.continuousOn.comp continuous_snd.snd.continuousOn (fun _ hz => hz.2.2.1)
  have htime : Continuous (fun z : I × (M × M) => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hf : ContinuousOn f S := by
    apply ((htime.continuousOn.smul (h₂.sub h₁)).add h₁).congr
    intro z _
    simp only [f,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,
      Pi.add_apply,Pi.smul_apply',Pi.sub_apply]
  let g := e.symm ∘ f
  have hg : ContinuousOn g S := e.symm.continuousOn.comp hf
    (fun z hz => (hrT (hfB hz)).1)
  refine ⟨⟨V,hV,hVG,g,hg,?_,?_,?_,?_,E,inferInstance,inferInstance,e,e x,r,hr,
    rfl,fun z hz => (hrT hz).1,fun _ => rfl⟩,⟨hs,mem_ball_self hr⟩⟩
  · intro u y z hy hz
    exact hInv _ (hfB (show (u,y,z) ∈ S from ⟨mem_univ _,hy,hz⟩))
  · intro y z hy _
    change e.symm (AffineMap.lineMap (e y) (e z) (0:ℝ)) = y
    simpa only [AffineMap.lineMap_apply_zero] using e.left_inv hy.1
  · intro y z _ hz
    change e.symm (AffineMap.lineMap (e y) (e z) (1:ℝ)) = z
    simpa only [AffineMap.lineMap_apply_one] using e.left_inv hz.1
  · intro u y hy
    change e.symm (AffineMap.lineMap (e y) (e y) (u:ℝ)) = y
    simpa using e.left_inv hy.1

/-- A finite-window stage uses a continuous mask, equal to one on an open
core and zero off a closed support contained in the chart read. -/
structure TimedWindow (L : C(I,M)) (G : Set M) where
  chart : ConvexWindow M G
  support : Set I
  closed_support : IsClosed support
  read_support : MapsTo L support chart.region
  core : Set I
  open_core : IsOpen core
  weight : C(I,ℝ)
  weight_bounds : ∀ t, weight t ∈ Icc 0 1
  one_on_core : ∀ t ∈ core, weight t = 1
  zero_off_support : ∀ t ∉ support, weight t = 0

theorem timed_window_at (L : C(I,M)) (W : ConvexWindow M G) {t : I}
    (ht : L t ∈ W.region) : ∃ V : TimedWindow L G, t ∈ V.core := by
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp (W.open_region.preimage L.continuous) t ht
  let a := r/3
  have ha : 0 < a := by dsimp [a]; linarith
  have ha2 : 2*a < r := by dsimp [a]; linarith
  let w := fun v : I => max 0 (min 1 (2-dist v t/a))
  have hw : Continuous w := continuous_const.max
    (continuous_const.min (continuous_const.sub ((continuous_id.dist continuous_const).div_const a)))
  refine ⟨⟨W,closedBall t (2*a),isClosed_closedBall,?_,ball t a,isOpen_ball,
    ⟨w,hw⟩,?_,?_,?_⟩,mem_ball_self ha⟩
  · intro v hv
    exact hrV ((mem_closedBall.mp hv).trans_lt ha2)
  · intro v
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  · intro v hv
    have h : dist v t/a < 1 := (div_lt_iff₀ ha).mpr (by simpa only [one_mul] using (mem_ball.mp hv))
    change max 0 (min 1 (2-dist v t/a)) = 1
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  · intro v hv
    have h : 2 ≤ dist v t/a := (le_div_iff₀ ha).mpr (le_of_lt (not_le.mp
      (fun h => hv (mem_closedBall.mpr h))))
    change max 0 (min 1 (2-dist v t/a)) = 0
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem finite_timed_windows (L : C(I,M)) {J : Set I} (hJ : IsCompact J)
    (hlocal : ∀ t ∈ J, ∃ W : ConvexWindow M G, L t ∈ W.region) :
    ∃ (W : J → TimedWindow L G) (s : Finset J),
      ∀ t ∈ J, ∃ j ∈ s, (W j).weight t = 1 := by
  classical
  have h (t : J) : ∃ V : TimedWindow L G, t.val ∈ V.core := by
    obtain ⟨W,hW⟩ := hlocal t.val t.property
    exact timed_window_at L W hW
  choose W hW using h
  obtain ⟨s,hs⟩ := hJ.elim_finite_subcover (fun j => (W j).core)
    (fun j => (W j).open_core) (fun t ht => mem_iUnion.mpr ⟨⟨t,ht⟩,hW ⟨t,ht⟩⟩)
  refine ⟨W,s,?_⟩
  intro t ht
  obtain ⟨j,hj,hcore⟩ := mem_iUnion₂.mp (hs ht)
  exact ⟨j,hj,(W j).one_on_core t hcore⟩

end Poincare4D.H1.Handle.I3Middle
