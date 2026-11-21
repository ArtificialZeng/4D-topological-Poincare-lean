import I4CHalfPi0

/-! `FrontierComponentsMeetSide` preserved under single `.half s` `k = 1` subtractions (`I4CHalfMeetSide`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff unitInterval Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- `FrontierComponentsMeetSide U s` is preserved by any single `.half s` `k = 1` subtraction. -/
theorem frontierComponentsMeetSide_of_single_half_one {s : Side} {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .half s) (hk : (S 0).k = 1)
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hF : FrontierComponentsMeetSide U s X) :
    FrontierComponentsMeetSide U s Res.tail := by
  let T := trace .subtract X Res.tail
  let A : Set (W U) := frontier X ∪ (S 0).disk
  let B : Set (W U) := frontier Res.tail ∪ (Res.cocore 0).set
  have huS : (⋃ i : Fin 1, (S i).disk) = (S 0).disk := by
    ext w; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  have huC : (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
    ext w; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  have hRetA : StratRetract U T A := by dsimp only [T, A]; rw [← huS]; exact Res.retract_core
  have hRetB : StratRetract U T B := by dsimp only [T, B]; rw [← huC]; exact Res.retract_cocore
  obtain ⟨f, hf, hinj, hset, hbF, hdY, hsideRead, hflatSide⟩ :=
    cocore_half1_data Res.closed hp hk (Res.cocore 0)
  have hB_eq : B = frontier Res.tail ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) := by
    change frontier Res.tail ∪ (Res.cocore 0).set = _; rw [hset]
  obtain ⟨Hsc, _, hHsc1, hHscfix⟩ :=
    half_cocore_strong_retract isClosed_frontier f hf hinj hbF (hdY.trans fun _ hw hf' => hw (Res.closed.frontier_subset hf'))
  let eB : B ≃ₜ (frontier Res.tail ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) : Set (W U)) := Homeomorph.setCongr hB_eq
  obtain ⟨hAT, HA, hA0, hAT', hA1, hAfix, hAbot, hAtop⟩ := hRetA
  obtain ⟨hBT, HB, hB0, hBT', hB1, hBfix, hBbot, hBtop⟩ := hRetB
  intro x hx
  let xT : T := ⟨x, Res.nested (Res.closed.frontier_subset hx), hx.2⟩
  have hxA_j : JoinedIn T x (HA (1, xT)) :=
    ⟨⟨⟨fun u => HA (u, xT), HA.continuous.comp (continuous_id.prodMk continuous_const)⟩, hA0 xT, rfl⟩, fun u => hAT' u xT⟩
  have hex_s : ∃ w : T, JoinedIn T x w.val ∧ w.val ∈ sideSet U s := by
    rcases hA1 xT with hfrX | hdisk
    · obtain ⟨y, hyc, -, hys⟩ := hF (HA (1, xT)) hfrX
      have hyT : y ∈ T := hAT (Or.inl (connectedComponentIn_subset _ _ hyc))
      let : LocallyPathConnectedSpace (frontier X) := frontier_locallyPathConnected N
      rw [connectedComponentIn_eq_image hfrX] at hyc
      obtain ⟨z, hz, rfl⟩ := hyc
      obtain ⟨p⟩ := (connectedComponent_eq_iff_joined ⟨HA (1, xT), hfrX⟩ z).mp (connectedComponent_eq hz)
      exact ⟨⟨z.val, hyT⟩, hxA_j.trans ⟨p.map continuous_subtype_val, fun u => hAT (Or.inl (p u).property)⟩, hys⟩
    · have hstr : (S 0).disk ⊆ sideSet U s := by
        have h := (S 0).in_stratum; unfold HandleSiteR2.disk; rw [hp] at h ⊢; exact h
      exact ⟨⟨HA (1, xT), hAT (Or.inr hdisk)⟩, hxA_j, hstr hdisk⟩
  obtain ⟨w, hxw, hws⟩ := hex_s
  have hwB_s : HB (1, w) ∈ sideSet U s := by cases s with | bottom => exact hBbot 1 w hws | top => exact hBtop 1 w hws
  have hwB_j : JoinedIn T x (HB (1, w)) := hxw.trans
    ⟨⟨⟨fun u => HB (u, w), HB.continuous.comp (continuous_id.prodMk continuous_const)⟩, hB0 w, rfl⟩, fun u => hBT' u w⟩
  obtain ⟨pT, hpT⟩ := hwB_j
  let pB : Path (⟨x, Or.inl hx⟩ : B) ⟨HB (1, w), hB1 w⟩ :=
    ⟨⟨fun u => ⟨HB (1, ⟨pT u, hpT u⟩), hB1 _⟩,
      (HB.continuous.comp (continuous_const.prodMk (pT.continuous.subtype_mk hpT))).subtype_mk _⟩,
      Subtype.ext (by change HB (1, ⟨pT 0, _⟩) = x; rw [show (⟨pT 0, hpT 0⟩ : T) = xT from Subtype.ext pT.source]; exact hBfix 1 xT (Or.inl hx)),
      Subtype.ext (by change HB (1, ⟨pT 1, _⟩) = HB (1, w); rw [show (⟨pT 1, hpT 1⟩ : T) = ⟨HB (1, w), hBT' 1 w⟩ from Subtype.ext pT.target]; exact hBfix 1 _ (hB1 w))⟩
  have htarget_fr : ∃ y : frontier Res.tail, Joined (⟨x, Or.inl hx⟩ : B) ⟨y.val, Or.inl y.property⟩ ∧ y.val ∈ sideSet U s := by
    rcases hB1 w with hfrY | hcoc
    · exact ⟨⟨HB (1, w), hfrY⟩, ⟨pB⟩, hwB_s⟩
    · obtain ⟨q, hq, hfq⟩ := hset ▸ hcoc
      let e0 : Disk 3 := PiLp.single 2 ⟨0, by decide⟩ (1 : ℝ)
      have he0S : e0 ∈ sphere (0 : Disk 3) 1 := by simp [e0, PiLp.norm_single]
      have he0_sph : (e0, (0 : ℝ)) ∈ sphere (0 : Disk 3 × ℝ) 1 :=
        mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg e0)]; exact mem_sphere_zero_iff_norm.mp he0S)
      have hrim_fr : f (e0, 0) ∈ frontier Res.tail := hbF ⟨(e0, 0), ⟨he0_sph, sphere_subset_closedBall he0_sph, (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩
      have hrim_s : f (e0, 0) ∈ sideSet U s := hflatSide e0 (sphere_subset_closedBall he0S)
      have hconv : Convex ℝ (closedBall (0 : Disk 3 × ℝ) 1 ∩ {z | 0 ≤ z.2}) :=
        (convex_closedBall _ _).inter (convex_halfSpace_ge (LinearMap.snd ℝ (Disk 3) ℝ).isLinear 0)
      let seg (t : unitInterval) : Disk 3 × ℝ := (1 - (t : ℝ)) • q + (t : ℝ) • (e0, 0)
      have hseg (t : unitInterval) : seg t ∈ closedBall 0 1 ∩ {z | 0 ≤ z.2} :=
        hconv hq ⟨sphere_subset_closedBall he0_sph, (le_rfl : (0 : ℝ) ≤ 0)⟩ (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
      let pC : Path (⟨HB (1, w), hB1 w⟩ : B) ⟨f (e0, 0), Or.inl hrim_fr⟩ :=
        ⟨⟨fun t => ⟨f (seg t), Or.inr (hset.symm ▸ ⟨seg t, hseg t, rfl⟩)⟩,
          (hf.comp (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const))).subtype_mk _⟩,
          Subtype.ext (by change f (seg 0) = HB (1, w); have h0 : seg 0 = q := (by ext <;> simp [seg]); rw [h0, hfq]),
          Subtype.ext (by change f (seg 1) = f (e0, 0); have h1 : seg 1 = (e0, 0) := (by ext <;> simp [seg]); rw [h1])⟩
      exact ⟨⟨f (e0, 0), hrim_fr⟩, ⟨pB.trans pC⟩, hrim_s⟩
  obtain ⟨y, ⟨pxy⟩, hys⟩ := htarget_fr
  let pF : Path (⟨x, hx⟩ : frontier Res.tail) y :=
    ⟨⟨fun u => ⟨(Hsc (1, eB (pxy u))).val, hHsc1 _⟩,
      (continuous_subtype_val.comp (Hsc.continuous.comp (continuous_const.prodMk (eB.continuous.comp pxy.continuous)))).subtype_mk _⟩,
      Subtype.ext (by change (Hsc (1, eB (pxy 0))).val = x; rw [pxy.source]; exact congrArg (fun z : (frontier Res.tail ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) : Set (W U)) => z.val) (hHscfix 1 _ hx)),
      Subtype.ext (by change (Hsc (1, eB (pxy 1))).val = y.val; rw [pxy.target]; exact congrArg (fun z : (frontier Res.tail ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) : Set (W U)) => z.val) (hHscfix 1 _ y.property))⟩
  exact ⟨y.val, (connectedComponentIn_eq_image hx).symm.subset ⟨y, pathComponent_subset_component _ ⟨pF⟩, rfl⟩,
    Res.closed.frontier_subset y.property, hys⟩

end Poincare4D.H1.Handle.I4C
