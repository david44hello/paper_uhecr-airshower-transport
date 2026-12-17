# Kernel axiom audit

Lean reported dependencies for 38 distinct declarations in 38 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 4.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `AirShower.thm_2_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_10` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_3_1_concave` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_3_1_extreme` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_3_1_hessian` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_3_2_continuous` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_3_2_empty` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_3_2_interval` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_3_2_max` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_3_2_pure` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_3_3a` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_3_3b` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_4_1_ceiling` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_4_1_empty` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_4_1_equal` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_4_1_floor` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_4_1_proton` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_4_2_ceiling` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_4_2_cross` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_4_2_exact` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_4_2_floor` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_4_2_zero` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_5_1` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_5_2` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_5_2_exists` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_6` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_6_pure` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_7_1_fixed` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_7_1_ols` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_7_2_certify` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_7_2_sign` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_7_2_total` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_7_3` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_9_1` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_9_2` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_9_2_tmin` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_9_2_tol` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `AirShower.thm_2_9_3` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
