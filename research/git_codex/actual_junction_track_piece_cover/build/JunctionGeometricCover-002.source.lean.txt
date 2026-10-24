import JunctionLocalPlane
import JunctionPolarReadout
import Mathlib.Topology.MetricSpace.Thickening
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ThreeStageSmoothAtlas
open ManifoldRelativeImmersion (IPlane JFour)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fSrc fMap)

/-- A finite family of global smooth planes with compact parameter pieces
covers the actual fixed-phase junction level set in a uniform neighborhood. -/
theorem geometric_junction_cover (T : LevelTree) (w : Vertex T 2) (j : Bool) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ ε : ℝ, 0 < ε ∧ ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1)
      (K : Fin n → Set ℂ),
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
      ∀ (q : ℂ × ℂ) (hq : q ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j)),
        q.1.im ≤ 0 → (jPolarC (jNeg T w) j q).2 = (Real.pi/2:ℂ) →
        dist q (endpointCoord j 0) < ε →
          fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨q,hq⟩ ∈ ⋃ i,e i '' K i := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  let S : Set ℝ := Icc 0 Real.pi
  have hall : ∀ a : S, ∃ (U : Set (ℂ × ℂ)) (e : ℂ → ieSet T (T.children 1 w).1) (K : Set ℂ),
      IsOpen U ∧ angularAxis a ∈ U ∧ ContMDiff IPlane JFour ∞ e ∧ IsCompact K ∧
      ∀ p ∈ U, 0 ≤ p.1.re →
        (jPolarC (jNeg T w) j (blowSource j p)).2 = (Real.pi/2:ℂ) →
        ∀ hq : blowSource j p ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j),
          fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨blowSource j p,hq⟩ ∈ e '' K :=
    fun a => angular_local_plane T w j a a.2
  choose U e K hU hu he hK hcover using hall
  have haxis : Continuous angularAxis := by
    exact (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const
  have hcompact : IsCompact (angularAxis '' S) := isCompact_Icc.image haxis
  have hcovered : angularAxis '' S ⊆ ⋃ a : S,U a := by
    rintro _ ⟨a,ha,rfl⟩
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hu ⟨a,ha⟩⟩
  obtain ⟨t,ht⟩ := hcompact.elim_finite_subcover U hU hcovered
  let V : Set (ℂ × ℂ) := ⋃ a ∈ t,U a
  have hV : IsOpen V := isOpen_biUnion (fun a _ => hU a)
  obtain ⟨d,hd,hdV⟩ := hcompact.exists_thickening_subset_open hV ht
  let idx : Fin (Fintype.card t) → S := fun i => ((Fintype.equivFin t).symm i : S)
  refine ⟨d/3,by positivity,Fintype.card t,fun i => e (idx i),fun i => K (idx i),
    fun i => he (idx i),fun i => hK (idx i),?_⟩
  intro q hq hneg hphase hdist
  let p := polarReadout j q
  have hpangle : p.1.im ∈ S := polarReadout_angle j q hneg
  have hpdist : dist p (angularAxis p.1.im)<d := by
    have hb := polarReadout_dist_bound j q
    dsimp [p]
    linarith
  have hpV : p ∈ V := hdV (mem_thickening_iff.mpr
    ⟨angularAxis p.1.im,⟨p.1.im,hpangle,rfl⟩,hpdist⟩)
  obtain ⟨a,hat,hpa⟩ := mem_iUnion₂.mp hpV
  have hprec : blowSource j p=q := polarReadout_reconstruct j q
  have hq' : blowSource j p ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j) := by rw [hprec]; exact hq
  have hc := hcover a p hpa (polarReadout_nonneg j q) (by rw [hprec]; exact hphase) hq'
  have hidx : idx (Fintype.equivFin t ⟨a,hat⟩)=a := by simp [idx]
  apply mem_iUnion.mpr
  refine ⟨Fintype.equivFin t ⟨a,hat⟩,?_⟩
  simpa only [hidx,hprec] using hc

end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.geometric_junction_cover
