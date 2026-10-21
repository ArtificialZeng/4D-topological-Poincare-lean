# DS-202-NATIVE-QHI-FACE-SIGN (assigned by Claude, leader)

Prove ONLY `Poincare4D.NativeRelativeCriticalSwap.NativeQHiFaceSign.nativeQHiFaceSignTarget_proof :
NativeQHiFaceSignTargets.nativeQHiFaceSignTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)` (with `[T2Space P]`)
in a NEW file `source/NativeQHiFaceSign.lean` (first line `import NativeQHiFaceSignTarget`; copy the
open/attribute/variable/instance header of the Target; namespace `...NativeQHiFaceSign`).
Do not edit the frozen Target, the Audit, environment/ files, Git, or anything outside this scope.

Statement: SAME raw D/F/hg/hp/hq/ε/chart/gap/C/K/G. (1) `2*K.δ<k.uB`; (2) for y in the literal
q coordinate region with `g ((D.chart q hq).χ y)=k.middle.hi₁`, `k.uB≤C.σ*uq y`.
Consumer: native q positive-region face (reference CancelFlowQ2 211–247, assigned to Codex).

Exact proof route (all names verified to exist; copy these blocks):
- `intro p q D F hp hq hg ε hε hchart hlt C K G; dsimp only` then `let k := GoodCancelConsts.parameters C K hg hε hchart hlt`.
- uB² formula — copy VERBATIM the `hUBsq` block from
  /Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_qregion_first_face/source/NativeQRegionFirstFace.lean
  (uses `CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt`, `.eta_pos`, `C.nu_eq`).
- `C.nu_eq : C.data.ν = upperEps D hq ε`, and `upperEps D hq ε` unfolds to `((D.chart q hq).r₀^2/2+ε)/2`
  (`unfold upperEps` or `simp only [upperEps]`). So `k.uB^2 > ε`. `K.hδsq : 4*K.δ^2<ε`, `K.hδ : 0<K.δ`.
  Get `2*K.δ<k.uB` from `(2*K.δ)^2<k.uB^2` with `pow_lt_pow_iff_left₀` (need `0≤k.uB`: `k.uB` is `Real.sqrt _`
  after `rw [C.nu_eq]`, or derive from the square).
- Height formula — copy VERBATIM the `hRle` and `hheight` blocks from the same LEAD-002 file
  (`(D.chart q hq).hnorm`, `morseNormalForm_split`, `CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq`).
  `morseNorm 5 y^2<3*ε` for y in the region: `(NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof
  D F hp hq hg hε hchart hlt C K G).norm_sq_lt y hy`.
- `have hhi : k.middle.hi₁=g q-C.data.ν-bufferEta D hp hq ε/4 := rfl`.
- Then uq²=uB²+‖posPart‖² ≥ uB². `C.sigma_cases : C.σ=1 ∨ C.σ=-1`. Region field `hy.1 : -(2*K.δ)≤C.σ*uq y`.
  If `C.σ*uq y<0` then `C.σ*uq y≤-k.uB<-(2*K.δ)`, contradiction; so `k.uB≤C.σ*uq y` (nlinarith with σ²=1).

Build: `python3 environment/build.py NativeQHiFaceSign` (repeat until exit 0; every attempt is kept).
Then `python3 environment/build.py AuditQHiFaceSign` must print DS202_QHI_FACE_SIGN_ALL_OWNED_STD3_SAFETY_PASS
and DS202_QHI_FACE_SIGN_EXACT_CONSUMER_PASS. No sorry/admit/axiom/unsafe. Then write REPORT.md
(receipt paths, theorem name, honest scope: pointwise only). Leader commits; you do not use Git.
