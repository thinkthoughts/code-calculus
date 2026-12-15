"""Classification of the nonabelian-orbit rebuild skip bucket (synthetic)."""

import unittest

from machine.experiments.parent_rebuild_classification import (
    fit_presentation,
    two_block_form,
)
from machine.neighbourhood_source import _table_info, build_presentation, dihedral_table


def _dihedral_entry():
    info = _table_info(dihedral_table(6, "blocked"))
    pres = {"family": "dihedral", "group": "D_6 (blocked)", "info": info,
            "a": (0, 1, 3), "b": (0, 2, 4)}
    state = build_presentation(pres)
    relabel = {q: i for i, q in enumerate(state.Q)}
    return {"n": state.n(), "k": state.k(),
            "distance": {"d": 2},
            "checks": state.to_challenge_checks(relabel)}


class ClassificationTests(unittest.TestCase):

    def test_two_block_form_and_fit_on_a_dihedral_entry(self):
        entry = _dihedral_entry()
        self.assertTrue(two_block_form(entry))
        fitted = fit_presentation(entry)
        self.assertIsNotNone(fitted)
        self.assertIn(fitted["family"], {"dihedral", "bivariate-bicycle", "cyclic"})

    def test_non_two_block_entry_is_not_classified(self):
        entry = {"n": 6, "checks": {"X": [[0, 1]], "Z": [[2, 3]]}}
        self.assertFalse(two_block_form(entry))
        self.assertIsNone(fit_presentation(entry))


if __name__ == "__main__":
    unittest.main()
