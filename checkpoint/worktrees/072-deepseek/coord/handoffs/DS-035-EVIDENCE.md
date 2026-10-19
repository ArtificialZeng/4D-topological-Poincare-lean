# DS-035 build evidence (measured)

Measured UTC window (from before the ACK to the last compile):

- work started: 2026-10-19T02:46:44Z
- compile 1: 02:46:54Z → 02:46:59Z (5 s, warm-up run writing to a not-yet-created output dir)
- compile 2: 02:47:02Z → 02:47:05Z (3 s, **exit 0**, olean 274448 bytes)
- work ended (after commit preparation): see the END_UTC line of the commit log message

Compiles used: **2** of the permitted 24; measured compile time **8 s**, well inside the 30-minute
bound (which was therefore not exhausted — and is not claimed to be).

Command (official 4.35, LEAN_PATH = /tmp/ds35 : the Codex point_ambient_repair objects : the
inherited regular_disk_point_fibration environment):

```
lean --root=research/git_deepseek/DS-035-front-point-fibration -DautoImplicit=false \
  research/git_deepseek/DS-035-front-point-fibration/DS035PointRestrictionLift.lean \
  -o /tmp/ds35/DS035.olean
```

Terminal axiom queries printed by the same run (standard three only):

```
'DS035.exists_front_preserving_lift'      depends on axioms: [propext, Classical.choice, Quot.sound]
'DS035.neighborhood_lift_point'           depends on axioms: [propext, Classical.choice, Quot.sound]
'DS035.standard_face_lifting_point'       depends on axioms: [propext, Classical.choice, Quot.sound]
'DS035.disk_point_restriction_fibration'  depends on axioms: [propext, Classical.choice, Quot.sound]
```

Source SHA256:
a27b4ba4dd771c8547f5b49fcd25f05084365dc24eff7a4d693d94df71e40624  research/git_deepseek/DS-035-front-point-fibration/DS035PointRestrictionLift.lean
