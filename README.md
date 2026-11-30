# COMP3070 Coursework 2 — Group L

This Python solver finds valid step-to-user assignments for the Workflow Satisfiability Problem (WSP). It supports authorisations, binding-of-duty, separation-of-duty, at-most-k, and one-team constraints.

## Run the solver

Open a terminal in the folder containing `wsp_solver.py`. The solver was tested with Python 3.13.

Install the dependencies and run a supplied example with the default CP-SAT method:

```bash
python -m pip install -r requirements.txt
python wsp_solver.py instances/example1.txt
```

Use `--method` to select a different solver:

```bash
python wsp_solver.py instances/example1.txt --method smt
python wsp_solver.py instances/example1.txt --method pattern
```

| Method | Approach | Dependency |
| --- | --- | --- |
| `cp-sat` (default) | Boolean step-to-user assignment model | OR-Tools |
| `smt` | Integer step-to-user assignment model | Z3 |
| `pattern` | Step partitions and bipartite matching | Python standard library |

Pass a different file path to solve another instance. Use `--timeout SECONDS` to set a per-instance time limit and `--workers N` to override the CP-SAT worker count. Run `python wsp_solver.py --help` for the full command-line syntax.

## Read the output

The command prints a JSON object. Python callers can also import `Solver` from `wsp_solver` and pass it an instance path to get the same fields as a dictionary.

| Field | Meaning |
| --- | --- |
| `sat` | `sat` if a valid assignment exists, or `unsat` if the solver proves none exists. |
| `sol` | A list of step-to-user assignments for one valid plan, or an empty string for `unsat`. |
| `mul_sol` | `this is the only solution`, `other solutions exist`, or `unknown (timeout)`. An empty string indicates `unsat`. |
| `exe_time` | Elapsed time in milliseconds, including instance parsing. |

If the time limit expires after a valid assignment is found, the solver can return `sat` with `mul_sol` set to `unknown (timeout)`. If the time limit expires before the solver determines whether the instance is satisfiable, it raises `TimeoutError`.

## Repository contents

- `wsp_solver.py` contains the input parser, all three solving methods, and assignment validation.
- `requirements.txt` lists the dependencies for CP-SAT and SMT.
- `instances/` and `addition-example/` contain example and benchmark instances. Files ending in `-solution.txt` are reference outputs.
- The [coursework report](COMP3070_Coursework_2_Final_Report_Group_L.pdf) contains the formulations and benchmark results.
