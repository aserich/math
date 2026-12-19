# File and variable guide

[run.json](results/run.json) pins the data generator, solver and plan. [run.log](results/run.log) records progress, peak resident memory in MiB and the system time command output. The cell files under **results** use the prefix main, null or example, followed by n and ten times b. The row number rep starts at zero. To regenerate a single draw, run this in the directory with the Python dependencies installed.

~~~python
from experiment import Cell, trial
data, errors, scores, energy, fits, truth = trial(Cell(1, 8, 25), 39, retain=True)
~~~

The scores and fitted plan indices use the displayed list order. The truth array contains the correct row numbers in the second and third list for each displayed first-list row. Each triple is indexed by $(in+j)n+k$.

## Raw observations

| Columns | Definition |
|---|---|
| design, n, b10, rep | Sample stream identifiers. Design 1 is the main grid, 2 is independent noise, 3 is the separate d = n example. |
| draw_us | Time to simulate, shuffle and build pair scores and row norms in microseconds. |
| pair_rows, screen_rows | Number of fully correct anchor triples from separate linear assignments and layered screening. |
| pair_us, screen_us | Wall time of each comparator in microseconds, excluding common input preparation. |
| screen_kept, screen_abort | Count of disjoint triples before completion and the abort flag. |
| half_slack | Minimum nonplanted dual slack using the diagnostic half-edge prices. Positive means the certificate passes. |

Each of **linear** and **transform** prefixes the following columns.

| Suffix | Definition |
|---|---|
| status | Correct, wrong integral or fractional for a strict optimum. For an equal alternative, a distinct feasible plan beats or ties truth. Unresolved and error count as failures. |
| us | Wall time in microseconds including pricing, solver calls and verification. |
| certificate | Strict if all off-support dual inequalities have a positive verified gap. Equal alternative if another exact rational plan has the same score as the returned plan. |
| gap | Certified lower bound on dual slack off the support. This is influenced by the verification perturbation and is unsuitable for comparing signal strength. |
| hit_numer, denom | Total mass allocated to the planted triples equals hit_numer divided by denom. Divide by n as well for the planted mass fraction. |
| integral, candidate_truth | Whether the numerical candidate is integral and whether its support equals truth, prior to the success check. |
| gain | Objective of the returned solution minus the planted objective using floating evaluation. Very small discrepancies for identical solutions arise from summation order. |
| support | Number of strictly positive columns in the reconstructed plan. |
| pivots, rounds, calls, pool | Total simplex pivots, total pricing rounds, solve sequences including the dual search, and largest column pool reached. |

## Summary

[by_cell.csv](summary/by_cell.csv) contains denominators, objective-independent sample counts, discordances, intervals, corrected tests, solution diagnostics and timing summaries. Rates and differences are fractions. The delta sign is transformed minus ordinary. A method's **non_integral** count includes any nonunique candidate returned with fractional masses. Its **fractional** count covers strictly certified fractional optima. The **equal** count refers to proven equal alternatives to the returned candidate, including alternatives already better than truth. The counts in **tied_truth** and **beaten_truth** directly refer to the planted assignment.

[totals.json](summary/totals.json) is organized by analysis group. The primary group has exactly nine equally weighted cells. The main group also includes the two outer b values at each n, for 15 cells in all. Only the primary comparison uses the planned pooled interval for inference. The **sensitivity** bounds allow every unresolved trial to switch classification, holding certified decisions fixed.

[integer.csv](summary/integer.csv) is the secondary check of every fractional linear result outside the noise controls. [validation.json](summary/validation.json) is the independent full-matrix replay log. [examples.json](examples.json) stores three illustrative, post-selected score tables and witnesses in exact binary64 hexadecimal representation. Those examples demonstrate possibility, never frequency.
