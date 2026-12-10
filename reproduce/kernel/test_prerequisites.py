"""Unit tests for CLI prerequisite diagnostics; no network or installers."""
import unittest
from unittest.mock import patch
import verify_A141399 as driver


class PrerequisiteTests(unittest.TestCase):
    def test_windows(self):
        msg = driver.installation_help(["git", "elan"], "Windows")
        for cmd in ("winget install --id Git.Git", "winget install --id Lean.Elan",
                    "curl.exe -L", "powershell.exe -ExecutionPolicy Bypass"):
            self.assertIn(cmd, msg)

    def test_mac(self):
        msg = driver.installation_help(["git", "elan"], "Darwin")
        self.assertIn("xcode-select --install", msg)
        self.assertIn("brew install git", msg)
        self.assertIn("sh elan-init.sh", msg)

    def test_linux(self):
        msg = driver.installation_help(["git", "elan"], "Linux")
        for cmd in ("apt-get install git", "dnf install git", "pacman -S git",
                    "zypper install git", "sh elan-init.sh"):
            self.assertIn(cmd, msg)

    def test_only_missing_tool(self):
        msg = driver.installation_help(["elan"], "Windows")
        self.assertNotIn("winget install --id Git.Git", msg)
        self.assertIn("winget install --id Lean.Elan", msg)

    def test_both_missing(self):
        with patch.object(driver, "find_executable", return_value=None):
            with self.assertRaisesRegex(RuntimeError, "Missing prerequisites: git, elan"):
                driver.prerequisites()

    def test_both_present(self):
        with patch.object(driver, "find_executable", side_effect=lambda n: n):
            self.assertEqual(driver.prerequisites(), ("git", "elan"))


if __name__ == "__main__":
    unittest.main()
