"""Keep focused soundness commands separate from the full compiler build."""
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
import sys
import unittest
from unittest.mock import ANY, patch

import verify_soundness as runner


class SoundnessCliTest(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.lean = stack.enter_context(
            patch.object(runner.verify, "lean_toolchain", return_value=("lean", "version")))
        self.build = stack.enter_context(
            patch.object(runner.verify, "prepare_compiler", side_effect=AssertionError("full build")))

    def invoke(self, *args):
        with patch.object(sys, "argv", ["verify_soundness.py", *args]):
            runner.checks()

    def test_no_arguments_preserve_full_suite(self):
        with self.assertRaisesRegex(AssertionError, "full build"):
            self.invoke()
        self.lean.assert_called_once_with()
        self.build.assert_called_once_with()

    def test_help_is_available_without_toolchains(self):
        for args in [("-h",), ("--help",), ("--psi-compiler", "--help")]:
            with self.subTest(args=args), redirect_stdout(StringIO()) as output:
                self.invoke(*args)
                self.assertIn("full kernel suite", output.getvalue())
                self.assertIn("--synchronization", output.getvalue())
                self.assertIn("--psi-build-compiler", output.getvalue())
        self.lean.assert_not_called()
        self.build.assert_not_called()

    def test_unknown_or_ambiguous_modes_stop_before_setup(self):
        for args in [("--psi-syn",), ("--unknown",), ("typo",), ("--",),
                     ("--synchronization", "--typo"), ("--synchronization", "one", "two"),
                     ("--synchronization", "--psi-coop")]:
            with self.subTest(args=args), redirect_stderr(StringIO()) as errors:
                with self.assertRaises(SystemExit) as stop:
                    self.invoke(*args)
                self.assertEqual(stop.exception.code, 2)
                self.assertIn("usage:", errors.getvalue())
        self.lean.assert_not_called()
        self.build.assert_not_called()

    def test_worker_model_accepts_an_optional_checkout(self):
        for args, checkout in [((), None), (("omega",), Path("omega").resolve())]:
            with self.subTest(args=args), patch.object(runner, "check_synchronization") as check:
                self.invoke("--synchronization", *args)
                check.assert_called_once_with("lean", ANY, runner.check_theorems, checkout)
        self.build.assert_not_called()

    def test_psi_modes_preserve_arguments_and_dispatch(self):
        cases = [
            ("dispatch", runner.psi_compiler, "check_dispatch", ["--cli-snapshot", "a", "b"], {}),
            ("source-measure", runner.psi_compiler, "check", ["omega"], {"sources_only": True}),
            ("sync", runner.psi, "check", ["--interpreter", "path"], {"mode": "sync"}),
            ("saved", runner.psi, "check", ["a", "b", "c", "--kernel"], {"mode": "saved"}),
            ("build-compiler", runner.psi_compiler, "check", ["omega", "host"], {"build": True}),
            ("parallel", runner.psi_parallel, "check", [], {"build": False}),
        ]
        for name, module, function, args, kwargs in cases:
            with self.subTest(mode=name), patch.object(module, function) as check:
                self.invoke("--psi-" + name, *args)
                check.assert_called_once_with("lean", runner.check_theorems, args, **kwargs)
        self.build.assert_not_called()
