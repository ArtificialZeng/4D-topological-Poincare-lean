import R11FPort
import R11FCanonicalH5

noncomputable section

namespace Poincare4D.R11F

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H2R5Port H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B}

private theorem orbit_noncritical {p : W U} (hp_noncrit : p ∉ criticalSet B)
    (hp_dom : ∀ t : ℝ, (t, p) ∈ F.flow.domain)
    (hp_orb : ∀ t r : ℝ, (r, F.flow.map t p) ∈ F.flow.domain)
    (t : ℝ) : F.flow.map t p ∉ criticalSet B := by
  intro hcrit
  have hadd := F.flow.add (-t) t p (hp_dom t) (hp_orb t (-t)) (by simpa using hp_dom 0)
  have hzero : F.flow.map (-t + t) p = p := by
    rw [neg_add_cancel]
    exact F.flow.zero p (hp_dom 0)
  have hfix : F.flow.map (-t) (F.flow.map t p) = F.flow.map t p :=
    F.critical_fixed _ hcrit (-t) (hp_orb t (-t))
  have hp_eq : p = F.flow.map t p := hzero.symm.trans (hadd.trans hfix)
  exact hp_noncrit (hp_eq ▸ hcrit)

private theorem height_strictMono_along_orbit {p : W U} (hp_noncrit : p ∉ criticalSet B)
    (hp_dom : ∀ t : ℝ, (t, p) ∈ F.flow.domain)
    (hp_orb : ∀ t r : ℝ, (r, F.flow.map t p) ∈ F.flow.domain) :
    StrictMono (fun t : ℝ => F.flow.height (F.flow.map t p)) := by
  intro t₁ t₂ hlt
  have hadd := F.flow.add (t₂ - t₁) t₁ p (hp_dom t₁) (hp_orb t₁ (t₂ - t₁))
    (by simpa [sub_add_cancel] using hp_dom t₂)
  have heq : F.flow.map t₂ p = F.flow.map (t₂ - t₁) (F.flow.map t₁ p) := by
    simpa [sub_add_cancel] using hadd
  dsimp only
  rw [heq]
  exact F.strict (F.flow.map t₁ p) (t₂ - t₁) (hp_orb t₁ (t₂ - t₁)) (sub_pos.mpr hlt)
    (orbit_noncritical hp_noncrit hp_dom hp_orb t₁)


variable {Q : JointExportR4 B} (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk)

/- The MHA orbit argument uses the unchanged plus source and belt-level read.
The repaired record therefore has the same obstruction on such an orbit. -/
theorem repaired_h5_empty_of_forward_trapped_plus
    (i : ℕ) (c : ConnectedComponents (Pk.toR3.T.K.plus i)) (s : CompactTriadInterface.Sphere2)
    (w : W U)
    (hp_noncrit : ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val ∉ criticalSet B)
    (hp_dom : ∀ t : ℝ, (t, ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val) ∈ Q.flowExport.flow.domain)
    (hp_orb : ∀ t r : ℝ,
      (r, Q.flowExport.flow.map t ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val) ∈ Q.flowExport.flow.domain)
    (hw_lim : Tendsto (fun t : ℝ => Q.flowExport.flow.map t ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val)
      atTop (nhds w))
    (hw_cont : ContinuousAt Q.flowExport.flow.height w)
    (hw_le_M2 : ∀ y ∈ Pk.toR3.T.M2 i, Q.flowExport.flow.height w ≤ Q.flowExport.flow.height y) :
    IsEmpty (R2.H5Output Pk Ho) := by
  refine ⟨fun out => ?_⟩
  let p := ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val
  let T := (out.belts.plus i c).time s
  have harrive : out.belts.belt i (Sum.inr (Sum.inl c)) s = Q.flowExport.flow.map T p :=
    (out.belts.plus i c).arrive s
  have hM2 : Q.flowExport.flow.map T p ∈ Pk.toR3.T.M2 i :=
    harrive ▸ out.belt_level i (Sum.inr (Sum.inl c)) (mem_range_self s)
  have hle : Q.flowExport.flow.height w ≤ Q.flowExport.flow.height (Q.flowExport.flow.map T p) := hw_le_M2 _ hM2
  have hmono := height_strictMono_along_orbit (F := Q.flowExport) hp_noncrit hp_dom hp_orb
  have hlt : Q.flowExport.flow.height (Q.flowExport.flow.map T p) < Q.flowExport.flow.height (Q.flowExport.flow.map (T + 1) p) :=
    hmono (by linarith)
  have htend : Tendsto (fun t : ℝ => Q.flowExport.flow.height (Q.flowExport.flow.map t p))
      atTop (nhds (Q.flowExport.flow.height w)) := hw_cont.tendsto.comp hw_lim
  have hbound : Q.flowExport.flow.height (Q.flowExport.flow.map (T + 1) p) ≤ Q.flowExport.flow.height w :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨T + 1, fun t ht => hmono.monotone ht⟩)
  linarith

/-- Even-direction obstruction (flow height decreases toward `w` as `t → -∞`): dual
emptiness of `H5ReadR4 Pk H` when `w` lies below `a_j` and above `M²_i` in flow height. -/
theorem repaired_h5_empty_of_backward_trapped_plus
    (i : ℕ) (c : ConnectedComponents (Pk.toR3.T.K.plus i)) (s : CompactTriadInterface.Sphere2)
    (w : W U)
    (hp_noncrit : ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val ∉ criticalSet B)
    (hp_dom : ∀ t : ℝ, (t, ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val) ∈ Q.flowExport.flow.domain)
    (hp_orb : ∀ t r : ℝ,
      (r, Q.flowExport.flow.map t ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val) ∈ Q.flowExport.flow.domain)
    (hw_lim : Tendsto (fun t : ℝ => Q.flowExport.flow.map t ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val)
      atBot (nhds w))
    (hw_cont : ContinuousAt Q.flowExport.flow.height w)
    (hM2_le_w : ∀ y ∈ Pk.toR3.T.M2 i, Q.flowExport.flow.height y ≤ Q.flowExport.flow.height w) :
    IsEmpty (R2.H5Output Pk Ho) := by
  refine ⟨fun out => ?_⟩
  let p := ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val
  let T := (out.belts.plus i c).time s
  have harrive : out.belts.belt i (Sum.inr (Sum.inl c)) s = Q.flowExport.flow.map T p :=
    (out.belts.plus i c).arrive s
  have hM2 : Q.flowExport.flow.map T p ∈ Pk.toR3.T.M2 i :=
    harrive ▸ out.belt_level i (Sum.inr (Sum.inl c)) (mem_range_self s)
  have hle : Q.flowExport.flow.height (Q.flowExport.flow.map T p) ≤ Q.flowExport.flow.height w := hM2_le_w _ hM2
  have hmono := height_strictMono_along_orbit (F := Q.flowExport) hp_noncrit hp_dom hp_orb
  have hlt : Q.flowExport.flow.height (Q.flowExport.flow.map (T - 1) p) < Q.flowExport.flow.height (Q.flowExport.flow.map T p) :=
    hmono (by linarith)
  have htend : Tendsto (fun t : ℝ => Q.flowExport.flow.height (Q.flowExport.flow.map t p))
      atBot (nhds (Q.flowExport.flow.height w)) := hw_cont.tendsto.comp hw_lim
  have hbound : Q.flowExport.flow.height w ≤ Q.flowExport.flow.height (Q.flowExport.flow.map (T - 1) p) :=
    le_of_tendsto htend (eventually_atBot.mpr ⟨T - 1, fun t ht => hmono.monotone ht⟩)
  linarith

/-- Direct specialization to a `ConnectingR4` orbit inside an odd chunk `B_i` from its
2-handle `j = plusIndex c` to a 3-handle `k`: whenever `M²_i` lies above `handleCenterR4 (hB3 i k)`,
`H5ReadR4 Pk H` is empty. -/
theorem repaired_h5_empty_of_odd_B_connecting
    (i : ℕ) (c : ConnectedComponents (Pk.toR3.T.K.plus i)) (s : CompactTriadInterface.Sphere2)
    (k : Fin (B.core.raw.Bhandles i).three)
    (hconn : ConnectingR4 B Q.flowExport (hB3 B.core i k) (hB2 B.core i ((Pk.toR3.a.ksrc i).plusIndex c))
      ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val)
    (hp_orb : ∀ t r : ℝ,
      (r, Q.flowExport.flow.map t ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val) ∈ Q.flowExport.flow.domain)
    (hw_cont : ContinuousAt Q.flowExport.flow.height (handleCenterR4 B (hB3 B.core i k)))
    (hw_le_M2 : ∀ y ∈ Pk.toR3.T.M2 i, Q.flowExport.flow.height (handleCenterR4 B (hB3 B.core i k)) ≤ Q.flowExport.flow.height y) :
    IsEmpty (R2.H5Output Pk Ho) :=
  repaired_h5_empty_of_forward_trapped_plus Pk Ho i c s (handleCenterR4 B (hB3 B.core i k))
    hconn.2.2.1 hconn.2.2.2.1 hp_orb hconn.2.2.2.2.1 hw_cont hw_le_M2

section Support
variable {F : FlowExportR3 B} (p : PackageR3 B F)
  {H : ReturnedFamilyR3 p.J.toLegacy} {Hm : MinusReturned p.d.base}
  (move : OneMoveActionR4 F.flow p.d H Hm)

/-- A raw hit has to move. This uses the actual endpoint clearance, without
any assumption about which of the permitted regions covers the hit. -/
theorem raw_hit_mem_whole_support (i : ℕ) (k : Fin (B.core.raw.Bhandles i).three)
    (j : Fin (B.core.raw.Bhandles i).two) (x : W U)
    (hd : x ∈ (p.T.withPostPass p.X).Bdescending i k)
    (ha : x ∈ (p.T.withPostPass p.X).Bascending i j) :
    x ∈ (move.Bmove i).support := by
  by_contra hx
  have hfix := (move.Bmove i).fixed_outside 1 x hx
  exact Set.disjoint_left.mp (move.offB i k j) ⟨x,hd,hfix⟩ ha

include move in
/-- At a successor level, an off-plus raw hit can be supported in either
the actual minus tubes or the Casson region. -/
theorem raw_hit_off_plus_mem_minus_or_casson (i : ℕ)
    (k : Fin (B.core.raw.Bhandles (i+1)).three) (j : Fin (B.core.raw.Bhandles (i+1)).two)
    (x : W U) (hd : x ∈ (p.T.withPostPass p.X).Bdescending (i+1) k)
    (ha : x ∈ (p.T.withPostPass p.X).Bascending (i+1) j)
    (hoff : x ∉ ⋃ t, (H.Bchosen (i+1) t).tube.box.target) :
    x ∈ (⋃ t, (Hm.chosen i t).tube.box.target) ∪ (p.a.bsys (i+1)).casson.support := by
  have hs := move.support.2 i (raw_hit_mem_whole_support p move (i+1) k j x hd ha)
  rcases hs with (h | h) | h
  · exact (hoff h).elim
  · exact Or.inl h
  · exact Or.inr h

/-- The old port's additional plus-only premise still gives the contradiction. -/
theorem repaired_port_plus_only_false (out : R2.H5Output Pk Ho)
    (hs : ∀ i, (out.b.Bmove i).support ⊆ ⋃ t, (Ho.H.Bchosen i t).tube.box.target)
    (i : ℕ) (k : Fin (B.core.raw.Bhandles i).three) (j : Fin (B.core.raw.Bhandles i).two)
    (x : W U) (hd : x ∈ (Pk.toR3.T.withPostPass Pk.toR3.X).Bdescending i k)
    (ha : x ∈ (Pk.toR3.T.withPostPass Pk.toR3.X).Bascending i j)
    (hoff : x ∉ ⋃ t, (Ho.H.Bchosen i t).tube.box.target) : False :=
  hoff (hs i (raw_hit_mem_whole_support Pk.toR3 out.b.toOneMove i k j x hd ha))

/-- The X delta also forces an unmatched old K-minus hit into the
successor B support. Exclusion of just the plus tubes no longer fixes it. -/
theorem repaired_unmatched_Kminus_hit_mem_support (out : R2.H5Output Pk Ho)
    (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three)
    (c : ConnectedComponents (Pk.toR3.T.K.minus (i+1)))
    (hne : Pk.toR3.N.matching i k ≠ Sum.inr (Sum.inr c))
    (x : W U) (hD : x ∈ movedD Pk.toR3 out.x.Xmove i k)
    (hA : x ∈ (Pk.toR3.T.withPostPass Pk.toR3.X).Xascending i (Sum.inr (Sum.inr c))) :
    x ∈ (out.b.Bmove (i+1)).support := by
  by_contra h
  have hfix := (out.b.Bmove (i+1)).fixed_outside 1 x h
  have ha : x ∈ movedA Pk.toR3 out.b.Bmove i (Sum.inr (Sum.inr c)) := ⟨x,hA,hfix⟩
  exact Set.disjoint_left.mp ((out.x.delta i k (Sum.inr (Sum.inr c))).2 hne) hD ha

theorem repaired_unmatched_Kplus_hit_mem_support (out : R2.H5Output Pk Ho)
    (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three)
    (c : ConnectedComponents (Pk.toR3.T.K.plus i))
    (hne : Pk.toR3.N.matching i k ≠ Sum.inr (Sum.inl c))
    (x : W U) (hD : x ∈ movedD Pk.toR3 out.x.Xmove i k)
    (hA : x ∈ (Pk.toR3.T.withPostPass Pk.toR3.X).Xascending i (Sum.inr (Sum.inl c))) :
    x ∈ (out.b.Bmove i).support := by
  by_contra h
  have hfix := (out.b.Bmove i).fixed_outside 1 x h
  have ha : x ∈ movedA Pk.toR3 out.b.Bmove i (Sum.inr (Sum.inl c)) := ⟨x,hA,hfix⟩
  exact Set.disjoint_left.mp ((out.x.delta i k (Sum.inr (Sum.inl c))).2 hne) hD ha

end Support

section Canonical

variable {seed : OriginalRealization U} (C : CanonicalReturns seed)

/-- The same surviving forward orbit obstruction in the actual canonical
H4 wrapper. Only the unchanged plus time and level reads enter. -/
theorem canonical_h5_empty_of_forward_trapped_plus
    (i : ℕ) (c : ConnectedComponents (C.h3.toR3.T.K.plus i)) (s : Sphere2) (w : W U)
    (p : W U) (hp : p = ((C.h3.toR3.a.bsys i).a ((C.h3.toR3.a.ksrc i).plusIndex c) s).val)
    (hp_noncrit : p ∉ criticalSet C.blueprint)
    (hp_dom : ∀ t : ℝ, (t,p) ∈ C.joint.flowExport.flow.domain)
    (hp_orb : ∀ t r : ℝ,
      (r,C.joint.flowExport.flow.map t p) ∈ C.joint.flowExport.flow.domain)
    (hw_lim : Tendsto (fun t : ℝ => C.joint.flowExport.flow.map t p) atTop (nhds w))
    (hw_cont : ContinuousAt C.joint.flowExport.flow.height w)
    (hw_le_M2 : ∀ y ∈ C.h3.toR3.T.M2 i, C.joint.flowExport.flow.height w ≤
      C.joint.flowExport.flow.height y) : IsEmpty (CanonicalH5Output C) := by
  refine ⟨fun out => ?_⟩
  let F := C.joint.flowExport
  let t := (out.belts.plus i c).time s
  have ha : out.belts.belt i (Sum.inr (Sum.inl c)) s = F.flow.map t p := by
    rw [hp]
    exact (out.belts.plus i c).arrive s
  have hm : F.flow.map t p ∈ C.h3.toR3.T.M2 i :=
    ha ▸ out.belts.level i _ (mem_range_self s)
  have hle := hw_le_M2 _ hm
  have hmono := height_strictMono_along_orbit (F := F) hp_noncrit hp_dom hp_orb
  have hlt : F.flow.height (F.flow.map t p) < F.flow.height (F.flow.map (t+1) p) :=
    hmono (by linarith)
  have htend := hw_cont.tendsto.comp hw_lim
  have hbound : F.flow.height (F.flow.map (t+1) p) ≤ F.flow.height w :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨t+1,fun _ h => hmono.monotone h⟩)
  linarith

end Canonical
end Poincare4D.R11F
