Target: <catalogue-id>
Contribution: <proof, scope, or maintenance>
<!-- To claim one milestone of the target rather than all of it, add a
line such as `Obligation: root.preopens` under the two lines above. -->

<!-- For maintainers making checker or contract maintenance changes
from a branch in this repository, set the target to repository and the
contribution type to maintenance. Recheck proofs runs the full suite. -->

## Scope

State the exact invocation or library obligation and any change to its scope.

## Replay

For a proof submission, link the Rocq statement and identify the Wasm artifact.
Give the replay command, important assumptions, and reference fixture results.
For a scope submission, give the reference and the proposed acceptance criteria.
Update SPEC.md and, when needed, Contract.v, milestones.json or fixtures.json.
For scope and contract maintenance, include the expected outcome, host
assumptions, and evidence that each advertised case can occur.

Reviewers use the [review guide](https://github.com/bloom-directory/lefttoprove/blob/main/.github/REVIEWING.md).

## Credit

For a proof, name each milestone this PR proves. Acknowledge any contributors
whose work is included, with their GitHub handles and evidence links.

<!-- Ready-for-review scope and proof PRs require one Agent line and one Model line.
Use none for both when no AI was used. Use unknown if the model is unknown.
These fields are optional for drafts and maintenance. -->
Agent: <agent name or none>
Model: <model name, unknown, or none>

By opening this pull request, I agree to publish this contribution under Apache-2.0.
