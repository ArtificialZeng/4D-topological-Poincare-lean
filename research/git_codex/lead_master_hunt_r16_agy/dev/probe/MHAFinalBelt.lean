import H345Leaves

/-! Suspect #1: `FinalBeltDataR4.plus` uses the unmodified Morse flow `F.flow` on the
unmoved ascending sphere `a_j` of `B_i`. Any point on `a_j` lying on a complete orbit
converging to a critical point `w` separating it from `M²_i` makes `H5ReadR4 Pk H` EMPTY. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.MHA

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H3 H345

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

/-- Odd-direction obstruction (flow height increases toward `w`): if any point on the
unmoved ascending sphere `a_j` of `B_i` flows forward to a limit point `w` (such as a
3-handle center `handleCenterR4 B (hB3 B.core i k)`) with `height w ≤ height` on `M²_i`,
then `FinalBeltDataR4.plus` is unsatisfiable and `H5ReadR4 Pk H` is empty. -/
theorem h5Read_empty_of_forward_trapped_plus (Pk : PackageR3 B F) (H : H4ReadR4 Pk)
    (i : ℕ) (c : ConnectedComponents (Pk.T.K.plus i)) (s : CompactTriadInterface.Sphere2)
    (w : W U)
    (hp_noncrit : ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val ∉ criticalSet B)
    (hp_dom : ∀ t : ℝ, (t, ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val) ∈ F.flow.domain)
    (hp_orb : ∀ t r : ℝ,
      (r, F.flow.map t ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val) ∈ F.flow.domain)
    (hw_lim : Tendsto (fun t : ℝ => F.flow.map t ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val)
      atTop (nhds w))
    (hw_cont : ContinuousAt F.flow.height w)
    (hw_le_M2 : ∀ y ∈ Pk.T.M2 i, F.flow.height w ≤ F.flow.height y) :
    IsEmpty (H5ReadR4 Pk H) := by
  refine ⟨fun I => ?_⟩
  let p := ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val
  let T := (I.belts.plus i c).time s
  have harrive : I.belts.belt i (Sum.inr (Sum.inl c)) s = F.flow.map T p :=
    (I.belts.plus i c).arrive s
  have hM2 : F.flow.map T p ∈ Pk.T.M2 i :=
    harrive ▸ I.belt_level i (Sum.inr (Sum.inl c)) (mem_range_self s)
  have hle : F.flow.height w ≤ F.flow.height (F.flow.map T p) := hw_le_M2 _ hM2
  have hmono := height_strictMono_along_orbit hp_noncrit hp_dom hp_orb
  have hlt : F.flow.height (F.flow.map T p) < F.flow.height (F.flow.map (T + 1) p) :=
    hmono (by linarith)
  have htend : Tendsto (fun t : ℝ => F.flow.height (F.flow.map t p))
      atTop (nhds (F.flow.height w)) := hw_cont.tendsto.comp hw_lim
  have hbound : F.flow.height (F.flow.map (T + 1) p) ≤ F.flow.height w :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨T + 1, fun t ht => hmono.monotone ht⟩)
  linarith

/-- Even-direction obstruction (flow height decreases toward `w` as `t → -∞`): dual
emptiness of `H5ReadR4 Pk H` when `w` lies below `a_j` and above `M²_i` in flow height. -/
theorem h5Read_empty_of_backward_trapped_plus (Pk : PackageR3 B F) (H : H4ReadR4 Pk)
    (i : ℕ) (c : ConnectedComponents (Pk.T.K.plus i)) (s : CompactTriadInterface.Sphere2)
    (w : W U)
    (hp_noncrit : ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val ∉ criticalSet B)
    (hp_dom : ∀ t : ℝ, (t, ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val) ∈ F.flow.domain)
    (hp_orb : ∀ t r : ℝ,
      (r, F.flow.map t ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val) ∈ F.flow.domain)
    (hw_lim : Tendsto (fun t : ℝ => F.flow.map t ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val)
      atBot (nhds w))
    (hw_cont : ContinuousAt F.flow.height w)
    (hM2_le_w : ∀ y ∈ Pk.T.M2 i, F.flow.height y ≤ F.flow.height w) :
    IsEmpty (H5ReadR4 Pk H) := by
  refine ⟨fun I => ?_⟩
  let p := ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val
  let T := (I.belts.plus i c).time s
  have harrive : I.belts.belt i (Sum.inr (Sum.inl c)) s = F.flow.map T p :=
    (I.belts.plus i c).arrive s
  have hM2 : F.flow.map T p ∈ Pk.T.M2 i :=
    harrive ▸ I.belt_level i (Sum.inr (Sum.inl c)) (mem_range_self s)
  have hle : F.flow.height (F.flow.map T p) ≤ F.flow.height w := hM2_le_w _ hM2
  have hmono := height_strictMono_along_orbit hp_noncrit hp_dom hp_orb
  have hlt : F.flow.height (F.flow.map (T - 1) p) < F.flow.height (F.flow.map T p) :=
    hmono (by linarith)
  have htend : Tendsto (fun t : ℝ => F.flow.height (F.flow.map t p))
      atBot (nhds (F.flow.height w)) := hw_cont.tendsto.comp hw_lim
  have hbound : F.flow.height w ≤ F.flow.height (F.flow.map (T - 1) p) :=
    le_of_tendsto htend (eventually_atBot.mpr ⟨T - 1, fun t ht => hmono.monotone ht⟩)
  linarith

/-- Direct specialization to a `ConnectingR4` orbit inside an odd chunk `B_i` from its
2-handle `j = plusIndex c` to a 3-handle `k`: whenever `M²_i` lies above `handleCenterR4 (hB3 i k)`,
`H5ReadR4 Pk H` is empty. -/
theorem h5Read_empty_of_odd_B_connecting (Pk : PackageR3 B F) (H : H4ReadR4 Pk)
    (i : ℕ) (c : ConnectedComponents (Pk.T.K.plus i)) (s : CompactTriadInterface.Sphere2)
    (k : Fin (B.core.raw.Bhandles i).three)
    (hconn : ConnectingR4 B F (hB3 B.core i k) (hB2 B.core i ((Pk.a.ksrc i).plusIndex c))
      ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val)
    (hp_orb : ∀ t r : ℝ,
      (r, F.flow.map t ((Pk.a.bsys i).a ((Pk.a.ksrc i).plusIndex c) s).val) ∈ F.flow.domain)
    (hw_cont : ContinuousAt F.flow.height (handleCenterR4 B (hB3 B.core i k)))
    (hw_le_M2 : ∀ y ∈ Pk.T.M2 i, F.flow.height (handleCenterR4 B (hB3 B.core i k)) ≤ F.flow.height y) :
    IsEmpty (H5ReadR4 Pk H) :=
  h5Read_empty_of_forward_trapped_plus Pk H i c s (handleCenterR4 B (hB3 B.core i k))
    hconn.2.2.1 hconn.2.2.2.1 hp_orb hconn.2.2.2.2.1 hw_cont hw_le_M2

end Poincare4D.MHA
