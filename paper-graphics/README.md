# Paper Graphics

Generate TikZ plots and statistics from Yardbird benchmark results.

## December 2026 Ivy and QTS comparisons

From the Yardbird root, use the paper-graphics environment and Typst 0.14 or later.

```bash
paper-graphics/.venv/bin/python paper-graphics/ivy_qts.py
```

The [CAV discussion sheet](../output/pdf/ivy-qts-cav.pdf) compares two fixed
policies with concrete Z3 on both suites. The [tool paper workbook](../output/pdf/ivy-qts-tool.pdf)
adds all 14 Ivy configurations, the seven complete December 2 QTS configurations
and the December 7 sweep of 36 configurations. The comparison uses the existing
Garden parser, report template, table helpers, figure exporter and QTS workbook plots.
It leaves the manuscripts and original AWS reports in place.

The script uses the following files under `benchmark_results/main_eval` or
the directory provided with `--runs`.

| AWS run | Inputs to the comparison |
| --- | --- |
| `ivy-final-r1-aws-20261205_141843`, `ivy-final-r2-aws-20261205_141848`, `ivy-final-r3-aws-20261205_141855` | Each `run.json` and the Garden JSON files under `raw/`. Counts are means of three repetitions on 30 protocols. |
| `qts-portfolio-depth30-500s-aws-20261202_131832` | `run.json` and seven complete `raw/` configurations on 455 files. The Z3 native-QI worker failed. Both selected policies use prefer-source ranking. |
| `qts-non-ai-depth30-500s-aws-20261207_201326` | `run.json`, `report/data/qts_coverage_totals.csv` and the three `report/assets/portfolio-*.pdf` files from the December workbook. The two concrete baselines are from December 2. |

The worked example uses [the Szymanski figure](../output/tool-paper/szymanski.svg).
The [CAV](report/ivy-qts-cav.typ) and [tool](report/ivy-qts-tool.typ) text describes
these particular runs. The script regenerates the tables and depth curves. Revisit
the interpretation and the example if changing the inputs. The source-to-VMT
inventory and verification steps are in the [methods notes](../output/tool-paper/benchmark-provenance.md).

The output directory defaults to `output` and can be changed with `--output`.
Its `paper-graphics/` folder contains the editable Typst sources, CSVs, a vector
figure and a LaTeX table. The `at_least_k` columns of `coverage.csv` include
every input with at least $k$ consecutive checkpoints by 500 seconds. Full
completion requires a successful exit within the deadline. The portfolio credits
each configuration with a separate 500-second budget per input.

For the CAV draft, keep the older 20-check figure intact. Copy
`paper-graphics/assets/ivy-qts-depth.pdf` from the output directory to
`figures/ivy-qts-depth30.pdf` and `paper-graphics/ivy-qts-table.tex` to
`figures/ivy-qts-table.tex`. The snippet uses `graphicx` and `booktabs`.

```tex
\begin{figure}[tb]
\centering
\includegraphics[width=\linewidth]{figures/ivy-qts-depth30.pdf}
\caption{Inputs reaching at least the indicated number of checks within
500 seconds. Ivy counts are means over three repetitions. QTS counts
come from one run per file. The first check is at depth zero.}
\label{fig:ivy-qts-depth}
\end{figure}
\input{figures/ivy-qts-table.tex}
```

## Exploratory Analysis

Generate the same reusable analysis exports used by `main_eval.py --generate-report`
without compiling the PDF workbook:

```bash
paper-graphics/.venv/bin/python paper-graphics/analyze.py \
  benchmark_results/main_eval/<run-id>/raw/**/*.json \
  --output-dir /tmp/yardbird-analysis
```

The output includes structured JSON, a Markdown summary, strategy and baseline
summary CSVs, normalized benchmark results, and per-benchmark comparison
classifications. Use `--baseline <strategy-id>` to override the default concrete
baseline and `--runtime-tie-pct <percent>` to change the default 5% tie band.

## TikZ Generator

```bash
python3 comparison_figure_generator.py <json_files...> [options]
```

### Arguments

- `json_files` - One or more benchmark JSON result files

### Options

**Output Types:**

- `--scatter` - Generate TikZ scatter plot
- `--tikz-table` - Generate LaTeX table
- `--table` - Print human-readable comparison table
- `--all` - Generate all graphics (default)

**Analysis:**

- `--instantiations` - Compute axiom instantiation statistics
- `--bmc-depth N` - BMC depth for instantiation calculation (default: 50)

**Strategy Selection:**

- `--strategy1 NAME` - First strategy for comparison (default: concrete)
- `--strategy2 NAME` - Second strategy for comparison (default: abstract)

**Output:**

- `--output-dir DIR` - Output directory for generated files (default: .)

### Examples

```bash
# Basic usage with multiple benchmark files
python3 comparison_figure_generator.py results1.json results2.json

# Runtime analysis only
python3 comparison_figure_generator.py results.json --scatter

# Detailed comparison with instantiation analysis
python3 comparison_figure_generator.py abstract.json concrete.json --table --instantiations

# Custom strategy comparison
python3 comparison_figure_generator.py results.json --strategy1 concrete --strategy2 interpolation
```

### Output Files

- `runtime_scatter.tikz` - Runtime comparison scatter plot
- `runtime_cactus_plot.tex` - Runtime cactus plot across all strategies
- `instantiation_cactus_plot.tex` - Axiom instantiation cactus plot
- `conflict_cactus_plot.tex` - Total solver conflicts cactus plot
- `results_table.tikz` - LaTeX table of results

**LaTeX Requirements:** `pgfplots`, `longtable`, `booktabs`

## Instantiation evaluation tables

Generate TeX tables directly from a four-way instantiation `main_eval` manifest
(or one or more Garden JSON files):

```bash
paper-graphics/.venv/bin/python paper-graphics/guided_tables.py \
  benchmark_results/main_eval/<run-id>/run.json \
  --output-dir benchmark_results/main_eval/<run-id>/report/guided_tables
```

The output includes `evaluation_summary.tex`, `runtime_details.tex`,
`instantiation_stats.tex`, and `api_usage.tex`, plus exact values in
`table_data.json`, `summary.csv`, and `benchmarks.csv`. Load `booktabs` and
`\input{...}` the desired fragments. They use full-width `table*` environments
for two-column papers. Compile `preview.tex` from the output directory to
inspect all tables together. Regular main_eval report generation automatically
exports these tables and adds their contents to the workbook for compatible
instantiation configurations.

Cost totals use embedded Garden `api_usage`; detailed JSONL supplies proposal
validation counts without billing the same calls twice. Missing logs leave
validation counters unknown (except confirmed zero-call runs). Installed
schemas count distinct `used_instances` within each benchmark; indexed
assertions use `total_instantiations_added`. These are separate from validated
proposals and successful guidance episodes. Timed-out runs often lack final
installation counters, so totals include explicit coverage and `*` markers.
Unknown charges are not zero. Spending excludes AWS compute, and runtime sums
are not the parallel AWS job duration. Common-solve medians use the intersection
of solved benchmarks across all displayed methods. Missing cores are reported
as missing evidence, never zero core utilization. The generator makes no solver
or model calls and rejects duplicate method/benchmark trials.
