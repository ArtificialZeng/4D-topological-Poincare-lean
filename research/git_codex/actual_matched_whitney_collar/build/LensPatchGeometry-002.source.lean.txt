import TwoMatchedEdges

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open WholeWhitneyCollar PrescribedLocalCornerPatch

def zeroPatch (η : ℝ) : Set Plane := cornerSourceZero '' openSquare (η/16)
def onePatch (η : ℝ) : Set Plane := cornerSourceOne '' openSquare (η/16)
def lowerPatch (δ η : ℝ) : Set Plane := lowerRibbonSource '' (edgeRibbonDomain δ η : Set Plane)
def upperPatch (δ η : ℝ) : Set Plane := upperRibbonSource '' (edgeRibbonDomain δ η : Set Plane)

theorem corner_patches_open {η : ℝ} (hs : η≤1/12) : IsOpen (zeroPatch η) ∧ IsOpen (onePatch η) :=
  source_corner_images_open (by linarith)

theorem edge_patches_open (δ η : ℝ) : IsOpen (lowerPatch δ η) ∧ IsOpen (upperPatch δ η) :=
  ⟨lowerRibbonSource.isOpenMap _ (edgeRibbonDomain δ η).isOpen,
    upperRibbonSource.isOpenMap _ (edgeRibbonDomain δ η).isOpen⟩

theorem zero_patch_bound {η : ℝ} {w : Plane} (hw : w∈zeroPatch η) : |w.1|<η/4 := by
  rcases hw with ⟨z,hz,rfl⟩
  change |z.1+z.2|<η/4
  rw [abs_lt]
  constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]

theorem one_patch_bound {η : ℝ} {w : Plane} (hw : w∈onePatch η) : |1-w.1|<η/4 := by
  rcases hw with ⟨z,hz,rfl⟩
  change |1-(1-z.1-z.2)|<η/4
  rw [abs_lt]
  constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]

theorem corner_patches_disjoint {η : ℝ} (hs : η≤1/12) : Disjoint (zeroPatch η) (onePatch η) := by
  rw [Set.disjoint_left]
  intro w h0 h1
  have H0 := (abs_lt.mp (zero_patch_bound h0)).2
  have H1 := (abs_lt.mp (one_patch_bound h1)).2
  linarith

theorem edge_scale_le_one {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : edgeScale t≤1 := by
  have h0 := Real.smoothTransition.nonneg (3*t-1)
  have h1 := Real.smoothTransition.le_one (3*t-1)
  have H0 : 0≤(1-edgeTransition t)*t := mul_nonneg (by exact sub_nonneg.mpr h1) ht.1
  have H1 : 0≤edgeTransition t*(1-t) := mul_nonneg h0 (sub_nonneg.mpr ht.2)
  dsimp [edgeScale]
  nlinarith

/-- The ACTUAL two ribbon images are disjoint: positive lens-edge separation
beats their common transverse width. No complement-based substitute is used. -/
theorem edge_patches_disjoint {δ η : ℝ} (hη : 0<η) (hs : η≤1/12) (hd : δ≤η/128) :
    Disjoint (lowerPatch δ η) (upperPatch δ η) := by
  rw [Set.disjoint_left]
  rintro w ⟨p,hp,hpw⟩ ⟨q,hq,hqw⟩
  have he : lowerRibbonSource p=upperRibbonSource q := hpw.trans hqw.symm
  have ht : p.2=q.2 := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change edgeScale p.2*p.1=q.2*(1-q.2)-edgeScale q.2*q.1 at hy
  rw [←ht] at hy
  have htp : η/16<p.2 := hp.2.1
  have htu : p.2<1-η/16 := hp.2.2
  have hps : p.1<δ := hp.1.2
  have hqs : q.1<δ := hq.1.2
  have ht0 : 0<p.2 := by linarith
  have ht1 : p.2<1 := by linarith
  have hprod : 0≤(p.2-η/16)*(1-η/16-p.2) := mul_nonneg (by linarith) (by linarith)
  have hgap : η/32≤p.2*(1-p.2) := by nlinarith
  have hscale := edge_scale_pos p.2
  have hsum : 0<p.1+q.1 := by
    by_contra! hnon
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hscale.le hnon]
  have hle := edge_scale_le_one ⟨ht0.le,ht1.le⟩
  have hmul := mul_le_mul_of_nonneg_right hle hsum.le
  nlinarith

/-- On a small corner overlap, all FOUR true corner parameter pairs remain
inside the original regular corner domain. -/
theorem join_parameters_in_square {δ η c : ℝ} (hη : 0<η) (hd : δ≤η/128)
    (hc : η≤c/4) {σ t : ℝ} (hσ : σ∈Ioo (-δ) δ) (ht : 0≤t) (htt : t≤η/4) :
    (t-σ,σ)∈openSquare c ∧ (σ,t-σ)∈openSquare c := by
  constructor <;> constructor <;> constructor <;> dsimp <;>
    linarith [hσ.1,hσ.2]

theorem corner_edge_zero {η t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hsmall : t<η/8) :
    diam t∈zeroPatch η ∧ upper t∈zeroPatch η := by
  have hη : 0<η := by linarith [ht.1]
  have hsq0 : (t,0)∈openSquare (η/16) := by
    constructor <;> constructor <;> dsimp <;> linarith [ht.1]
  have hsq1 : (0,t)∈openSquare (η/16) := by
    constructor <;> constructor <;> dsimp <;> linarith [ht.1]
  exact ⟨⟨(t,0),hsq0,by ext <;> simp [cornerSourceZero,diam]⟩,
    ⟨(0,t),hsq1,by ext <;> simp [cornerSourceZero,upper]⟩⟩

theorem corner_edge_one {η t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hsmall : 1-t<η/8) :
    diam t∈onePatch η ∧ upper t∈onePatch η := by
  have hη : 0<η := by linarith [ht.2]
  have hsq0 : (1-t,0)∈openSquare (η/16) := by
    constructor <;> constructor <;> dsimp <;> linarith [ht.2]
  have hsq1 : (0,1-t)∈openSquare (η/16) := by
    constructor <;> constructor <;> dsimp <;> linarith [ht.2]
  exact ⟨⟨(1-t,0),hsq0,by ext <;> simp [cornerSourceOne,diam]⟩,
    ⟨(0,1-t),hsq1,by ext <;> simp [cornerSourceOne,upper] <;> ring⟩⟩

theorem middle_edges_in_patches {δ η t : ℝ} (hδ : 0<δ) (hη : 0<η)
    (h0 : η/8≤t) (h1 : η/8≤1-t) :
    diam t∈lowerPatch δ η ∧ upper t∈upperPatch δ η := by
  have hz : (0,t)∈edgeRibbonDomain δ η := by
    constructor <;> constructor <;> dsimp <;> linarith
  exact ⟨⟨(0,t),hz,(ribbon_sources_edge t).1⟩,⟨(0,t),hz,(ribbon_sources_edge t).2⟩⟩

end Poincare4D.ActualMatchedWhitneyCollar
