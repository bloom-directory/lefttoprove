# Reviewing Left to Prove

Use GitHub's **Review changes** to approve or request changes. Review the current diff and record any exception in the review. A passing replay means Rocq proved the statement against the assembled Wasm. Scope review checks whether that statement is the right one.

## Scope and contract changes

Approve only after checking each item that applies.

- [ ] **Observable claim.** The milestone names the real export or invocation, supported inputs, expected returns or exit status, and observable output or host effects. `SPEC.md`, the milestone summary and the Rocq statement agree.
- [ ] **Execution guarantee.** For a completion claim, trace the actual entry point to a terminal outcome. Check that every required event, such as calling `root.exit` with the expected status, is on that execution. Use [`RootContract.command_completes`](../targets/root/Contract.v) for commands that exit through root. For other checkpoints, reuse `completes_through` with the execution relation for the real entry point.
- [ ] **Quantifiers.** Check what is guaranteed for every input or execution and what is only shown to exist. A safety or forwarding statement may be conditional. If a caller promises completion, its proof must establish that the condition holds at the actual intermediate state, including the required host progress.
- [ ] **Reachable cases.** Check that the assumptions can hold together. Use a Rocq witness for a modeled case where possible. Review a runnable fixture for each advertised success or error path and check that it matches the model's assumptions. A linking witness establishes only the imports and exports.
- [ ] **Counterexample.** Try to describe a broken implementation that could satisfy the statement. For exit, try one that writes the correct bytes but stalls. Look for implications with unproved premises, unconstrained existential states, and cases excluded by the preconditions. Add a negative regression when changing shared contract machinery.
- [ ] **Compatibility.** Check the pinned reference and invocation. Check that the diff preserves the statement of each proved milestone. Give a stronger statement its own milestone and retire the earlier one through the normal scope process.

## Proof and replay changes

- [ ] **Artifact and entry point.** The checked theorem uses the CI-assembled bytes and the export or invocation named by the scope. Check host glue separately where it falls outside the theorem.
- [ ] **Evidence.** CI is green for the PR against current `main`. Check the required proof, its assumptions, and the relevant fixture results. Scope and checker changes need **Recheck proofs**.
- [ ] **Credit.** Confirm the named milestone and contributor attribution. Check the required Agent and Model fields.

Apply both sections to maintenance that changes trusted contracts or the checker. For new kinds of milestones, add a checklist item when a review exposes a recurring gap.
