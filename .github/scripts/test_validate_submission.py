from pathlib import Path
import runpy
import tempfile
import unittest


validator = runpy.run_path(str(Path(__file__).with_name("validate-submission.py")))
first_unproven_token = validator["first_unproven_token"]
validate_scope = validator["validate_scope"]
validate_maintenance = validator["validate_maintenance"]
validate_obligation = validator["validate_obligation"]
validate_proof_changes = validator["validate_proof_changes"]
validate_provenance = validator["validate_provenance"]


class RocqTokenTests(unittest.TestCase):
    def test_comments_and_strings_are_ignored(self):
        source = '''
        (* Outer (* inner *) Parameter names, with "*)" inside the comment. *)
        Definition message := "The word ""Admitted"" is quoted, as is (*.".
        Definition my'Conjecture := 0.
        '''
        self.assertIsNone(first_unproven_token(source))

    def test_forbidden_tokens_after_comments_and_strings(self):
        for token in ("Admitted", "admit", "give_up", "Axiom", "Parameters", "Conjecture"):
            with self.subTest(token=token):
                source = f'(* Outer (* inner *) comment. *) Definition msg := "(*".\n{token}.'
                self.assertEqual(first_unproven_token(source), token)


class ObligationTests(unittest.TestCase):
    def test_optional_milestone_of_the_target(self):
        validate_obligation("Target: root\nContribution: scope\n", "root")
        self.assertEqual(validate_obligation("Target: root\nObligation: root.preopens\r\n", "root"), "root.preopens")
        self.assertEqual(validate_obligation("Target: root\n", "root"), "")

    def test_rejects_other_targets_malformed_ids_and_duplicates(self):
        for body in ("Obligation: cat.copy", "Obligation: root", "Obligation: root.",
                     "Obligation: root.Preopens", "Obligation: root.preopens\nObligation: root.exit"):
            with self.subTest(body=body), self.assertRaises(SystemExit):
                validate_obligation(body, "root")


class ScopeTests(unittest.TestCase):
    def setUp(self):
        self.target = Path("targets/cat")
        self.spec = str(self.target / "SPEC.md")

    def test_only_scope_files_are_allowed(self):
        validate_scope(self.target, [self.spec, str(self.target / "Contract.v"), str(self.target / "fixtures.json"),
                                     str(self.target / "milestones.json"), str(self.target / "run.conf"),
                                     str(self.target / "verify.conf")])
        for name in ("Proof.v", "cat.wat", "cat.wasm", "verify.sh"):
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, "only change"):
                validate_scope(self.target, [self.spec, str(self.target / name)])

    def test_spec_change_is_required(self):
        with self.assertRaisesRegex(SystemExit, "must change"):
            validate_scope(self.target, [str(self.target / "Contract.v")])

    def test_initial_scope_includes_replay_configuration(self):
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory)
            spec = str(target / "SPEC.md")
            config = target / "verify.conf"
            with self.assertRaisesRegex(SystemExit, "must provide .*verify.conf"):
                validate_scope(target, [spec])
            config.touch()
            validate_scope(target, [spec, str(config)])


class ProofTests(unittest.TestCase):
    def test_proofs_cannot_change_what_they_are_checked_against(self):
        folder = Path("targets/root")
        validate_proof_changes(folder, ["targets/root/Root.v", "targets/root/root.wat"])
        for name in ("Contract.v", "milestones.json", "verify.conf"):
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, "scope submission"):
                validate_proof_changes(folder, ["targets/root/Root.v", f"targets/root/{name}"])


class ProvenanceTests(unittest.TestCase):
    def test_accepts_names_human_only_and_unknown_model(self):
        for kind in ("scope", "proof"):
            for body in ("Agent: Example Agent\r\nModel: Example Model v2\r\n",
                         "Agent: none\nModel: none",
                         "Agent: Example Agent\nModel: unknown"):
                with self.subTest(kind=kind, body=body):
                    validate_provenance(body, kind, draft=False)

    def test_ready_submissions_reject_missing_blank_placeholder_and_duplicate_fields(self):
        for kind in ("proof", "scope"):
            for field, other in (("Agent", "Model: none"), ("Model", "Agent: none")):
                for line in ("", f"{field}: \t", f"{field}: <fill in>", f"{field}: one\n{field}: two"):
                    with self.subTest(kind=kind, field=field, line=line), self.assertRaisesRegex(SystemExit, f"{field}:"):
                        validate_provenance(f"{other}\n{line}", kind, draft=False)

    def test_optional_for_drafts_and_maintenance(self):
        for kind, draft in (("proof", True), ("scope", True), ("maintenance", False)):
            with self.subTest(kind=kind, draft=draft):
                validate_provenance("", kind, draft)


class MaintenanceTests(unittest.TestCase):
    def setUp(self):
        self.pull = {
            "head": {"repo": {"id": 1}},
            "base": {"repo": {"id": 1}},
        }
        self.changes = ["targets/wc/Contract.v", "targets/uniq/Uniq.v"]

    def test_accepts_same_repository_branch_with_full_recheck(self):
        validate_maintenance(self.pull, "repository", self.changes)

    def test_rejects_forks_and_detached_repository_references(self):
        for repository in ({"id": 2}, None):
            with self.subTest(repository=repository), self.assertRaisesRegex(SystemExit, "base repository"):
                pull = dict(self.pull, head={"repo": repository})
                validate_maintenance(pull, "repository", self.changes)

    def test_requires_reserved_target_and_full_recheck_path(self):
        with self.assertRaisesRegex(SystemExit, "Target: repository"):
            validate_maintenance(self.pull, "wc", self.changes)
        with self.assertRaisesRegex(SystemExit, "covered by Recheck proofs"):
            validate_maintenance(self.pull, "repository", ["targets/wc/Wc.v"])

    def test_milestone_registries_trigger_full_recheck(self):
        validate_maintenance(self.pull, "repository", ["targets/wc/milestones.json"])

    def test_target_config_changes_trigger_full_recheck(self):
        for name in ("run.conf", "verify.conf"):
            with self.subTest(name=name):
                validate_maintenance(self.pull, "repository", [f"targets/wc/{name}"])

    def test_shared_root_proofs_trigger_full_recheck(self):
        validate_maintenance(self.pull, "repository", ["targets/root/Root.v", "targets/cat/Cat.v"])

    def test_root_commands_trigger_full_recheck(self):
        for filename in ("run", "verify"):
            with self.subTest(filename=filename):
                validate_maintenance(self.pull, "repository", [filename])


if __name__ == "__main__":
    unittest.main()
