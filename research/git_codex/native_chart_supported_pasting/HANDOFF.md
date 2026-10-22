# One-chart native smooth paste — ready supplier

Use this scope's objects directory and import `NativeChartPasting`.

Namespace: `Poincare4D.NativeChartSupportedPasting`.

Actual function:

    chartSupportedPatch c f g U p := if p∈U then c.symm(g p) else f p

Actual main API argument order:

    chart_supported_paste_smooth c f g U I V K
      hV hU hUV hK hKU hf hg hsource htarget hmatch

Here hsource is f(U)⊆c.source, htarget is g(U)⊆c.target, and hmatch is EqOn g(c∘f)(U\K). No successful smoothness/continuity of the paste is an input. Closed K⊆U supplies the real seam germ.

Exact helpers: inside/outside; eqOff; inside_germ/outside_germ; arbitrary-open-plateau germ (`chart_supported_paste_plateau_germ`). Import `NativeChartPastingConsumer` for the fully expanded raw consumer and ACTUAL `IPlane.prod IPlane` source specialization `actual_product_native_chart_paste` on ℂ×ℂ.

CLI1 can consume immediately for branchCoordinateMix after its actual coordinate chart-target containment and off-support match are supplied. Root owns convex-jet rank; this packet does not overlap that or finite plumbing assembly. The physical halfspace target is retained; no Boundaryless hypothesis appears.

Official435 exact receipts, all-owned standard-three-axiom+safety count, source pins and preserved failures are in VERIFICATION.json / MANIFEST.json. Parent handles Git. Mathematical author stops writing after sealing; no Git/models/foreign edits were performed.
