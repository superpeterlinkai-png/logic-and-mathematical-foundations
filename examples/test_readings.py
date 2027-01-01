"""Finite cross-checks independent of the closed-form classification."""
from itertools import combinations, product
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from readings import (audit, classify, concrete, formula, gap, no_duplicates, rows, vectors)

def subsets(s):
    return [set(t) for k in range(len(s)+1) for t in combinations(s,k)]

def label(values):
    return "all" if all(values) else "some" if any(values) else "none"

class Checks(unittest.TestCase):
    def setUp(self):
        self.job = json.loads((ROOT/"examples"/"Readings.json").read_text(encoding="utf8"))

    def test_all_intervals(self):
        # 81 intervals, 81 pairs A subset R, 16 conclusions = 104,976 instances.
        universe = set(range(4))
        pairs = [(a,b) for b in subsets(universe) for a in subsets(b)]
        for lo,hi in pairs:
            tables = [lo | opt for opt in subsets(hi-lo)]
            for a,r in pairs:
                for b in subsets(universe):
                    good = [bool(a & s) and (a & s) <= b for s in tables]
                    effect = [g and not (s & r) <= b for g,s in zip(good,tables)]
                    self.assertEqual(classify(lo,hi,a,b,{"k":r}),
                                     {"support":label(good),"withdraw":{"k":label(effect)}})

    def test_conflict(self):
        report = audit(self.job)
        self.assertEqual(report["uniform_candidates"],[])
        self.assertEqual(report["smallest_joint_conflict"],["both_directions","one_direction"])
        a = report["cases"]["one_direction"]
        self.assertEqual(a["bounds"],{"support":"all","withdraw":{"given_p":"some"}})
        self.assertEqual(a["candidates"]["eq"]["lost_example"],
                         {"row":"01","smallest_distinguishing_set":["p","q"]})
        b = report["cases"]["both_directions"]["candidates"]["imp"]
        self.assertEqual(b["added"],["01"])
        self.assertEqual(b["inference"]["counterexample"],"01")

    def test_counterexample_in_same_table(self):
        self.assertEqual(classify(set(), {"x","y"}, {"x","y"}, {"x"}, {"i":{"x","y"}}),
                         {"support":"some","withdraw":{"i":"none"}})

    def test_common_candidate(self):
        self.job["cases"].pop()
        report = audit(self.job)
        self.assertEqual(report["uniform_candidates"],["imp"])
        self.assertIsNone(report["smallest_joint_conflict"])

    def test_joint_values(self):
        self.assertEqual(rows({"atoms":["x"],"laws":[],"observe":{"p":"x","q":["not","x"]}},
                              ["p","q"]), {"01":"0","10":"1"})
        self.assertEqual(gap("10",set(),["p","q"])["smallest_distinguishing_set"],[])

    def test_whole_support_family(self):
        u = set(range(3))
        for a,b,c in product(subsets(u), repeat=3):
            ps = dict(a=a,b=b,c=c)
            for goal in subsets(u):
                if not a&b&c or not (a&b&c) <= goal:
                    continue
                got = concrete(u,a&b&c,goal,{},ps)["minimal_supports"]
                ok = [s for s in subsets(ps) if u.intersection(*(ps[i] for i in s)) <= goal]
                self.assertEqual({frozenset(s) for s in got},
                                 {frozenset(s) for s in ok if not any(t<s for t in ok)})

    def test_vacuity(self):
        for t,a,expected in [(set(),{"x"},"empty_model"),({"x"},set(),"empty_antecedent")]:
            self.assertEqual(concrete(t,a,set(),{}, {})["status"],expected)

    def test_one_conditional_rule(self):
        self.job["models"]["third"] = {"atoms":["x","y","z"],
            "laws":[["if","x","y"], ["if","z",["if","y","x"]]],
            "observe":{"p":"x","q":"y"}}
        result = audit(self.job)
        self.assertEqual(result["supporting_candidates"],["third"])
        self.assertEqual(result["uniform_candidates"],["third"])

    def test_anchors_and_emptiness(self):
        case = self.job["cases"][0]
        case["models"] = self.job["models"]
        with self.assertRaises(ValueError):
            audit(self.job)
        del case["models"]
        for c in self.job["cases"]:
            c["required"] = []
            c["context"] = False
        result = audit(self.job)
        self.assertEqual(result["uniform_candidates"],["eq","imp"])
        self.assertFalse(result["inhabited_candidates"])
        self.assertFalse(result["supporting_candidates"])

    def test_input(self):
        with self.assertRaises(ValueError):
            json.loads('{"p":1,"p":2}', object_pairs_hook=no_duplicates)
        for x in [["not","p","p"],"unknown",["not"],["and",0,True]]:
            with self.assertRaises(ValueError):
                formula(x,["p"])
        self.job["cases"][0]["allowed"]=["00"]
        with self.assertRaises(ValueError):
            audit(self.job)

if __name__=="__main__":
    unittest.main()
