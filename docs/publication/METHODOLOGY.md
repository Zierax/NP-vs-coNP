# Methodology

How this research was conducted, and the rules that make its claims checkable.

---

## 1. The round structure

Research proceeds in numbered **rounds** (`R1`, `R2`, ...). Each round is one
unit of work with a fixed shape:

| part | content |
|---|---|
| **Trigger** | the question that motivated the round |
| **Move** | what was attempted |
| **Result** | what actually happened, with literal output |
| **Honesty** | what is *not* established, and why |
| **Status** | what changed in the record |

A round that produces only a positive result without attempting to kill it is
not accepted. Every direction must survive an attempt at falsification.

## 2. Evidence classes

Every claim in the record carries exactly one label:

| label | meaning | admissible when |
|---|---|---|
| **[cited]** | a theorem from the literature | the source is named |
| **[proven]** | proved within this record | the argument is written out |
| **[reproduced]** | a committed script re-ran and matched ground truth | the script exists and exits 0/expected |
| **[machine-checked]** | verified by TLC on a finite model | the module runs and explores ≥ 1 state |
| **[open]** | unresolved | always -- never upgraded without evidence |
| **[unverified]** | could not be checked | always stated, never hidden |

There is no seventh class. "It seems right" is not an evidence class.

## 3. The verification rules

These were adopted after the audit rounds and are enforced by gates:

1. **A solver is a theorem prover, not a tool.** No SAT-status claim is
   admissible until the solver has been validated against brute force.
2. **A verdict must be falsifiable.** A solver without an inconclusive state
   will answer everything, wrongly. Budget exhaustion must be reportable.
3. **A constant is not a computation.** A returned literal is not a result
   unless it was derived.
4. **Cross-round consistency is a test.** Two rounds that quote different
   numbers for the same object are a defect -- run the comparison.
5. **No numeric claim enters the record unless a committed script reproduces it.**
6. **A check that cannot fail is not a check.** Every positive gate carries a
   negative control that must fail.
7. **A skip is not a pass.** A solver that declines to answer on a tractable
   instance has not been validated.

## 4. The adversarial protocol

For every proposed mechanism:

1. Generate competing mechanisms, not one.
2. State the strongest objection to each.
3. Design the smallest experiment that could kill it.
4. Run it.
5. Keep the dead ends as constraints.

A negative result is retained as knowledge, not deleted.

## 5. Reproducibility contract

- Every harness is deterministic: exhaustive enumeration, or a fixed seed.
- No network, no timing dependence, no unstated environment requirements.
- Ground truth is always **computed**, never hand-written. (Hand-written
  expectations were themselves wrong twice in this record -- see
  `CORRECTIONS.md`.)
- Non-zero exit codes that represent findings are documented as such.

## 6. Human-AI collaboration

The research is directed by a human, with more than 15 large language models
participating. See `ATTRIBUTION.md`.

The division of labour that the record shows:
- **Models** generate candidate arguments, write code, and run checks.
- **The director** sets the question, decides when a claim is acceptable, and
  owns the final judgement.
- **The gates** -- not any participant -- decide what counts as verified.

That last point is the core of the methodology: authority is delegated to
reproducible checks rather than to any participant's confidence, human or
machine.
