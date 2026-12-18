"""Semantic regressions for offline importers, checked with independent Z3 queries."""

import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest
import z3

from tools.benchmark_translation import cubicle, ivy, ivy_vmt, mcmt, mypyvy
from tools.benchmark_translation.__main__ import main
from tools.benchmark_translation.core import Model, Unsupported, read, sexpr, safe, sha256, subst
from tools.benchmark_translation.encoding import encode


ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / 'examples' / 'quantified-transition-systems'


def check(model, formulas, extras=(), declarations=()):
    script = '\n'.join(sexpr(d) for d in model.declarations())
    script += '\n' + '\n'.join(declarations)
    script += '\n' + '\n'.join(sexpr(['assert', f]) for f in formulas)
    script += '\n' + '\n'.join('(assert ' + f + ')' for f in extras)
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(z3.parse_smt2_string(script))
    return solver.check()


class StructuredEncodingTests(unittest.TestCase):
    def test_structured_generation_is_separate_and_reproducible(self):
        path = 'mypyvy/examples/lockserv.pyv'
        source = (CORPUS / path).read_bytes()
        with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stdout(io.StringIO()):
            root = Path(directory)
            (root / path).parent.mkdir(parents=True)
            (root / path).write_bytes(source)
            inventory = {'benchmarks': [{'path': path, 'sha256': sha256(source)}]}
            (root / 'manifest.json').write_text(json.dumps(inventory))
            args = ['--root', directory]
            self.assertEqual(main(args), 0)
            baseline = root / 'generated-vmt'
            self.assertEqual(main([*args, '--structured']), 0)
            self.assertEqual(main([*args, '--check']), 0)
            self.assertEqual(main([*args, '--check', '--array-updates', 'stores',
                                   '--action-selectors', 'tagged', '--lift-action-parameters']), 0)
            variant = root / 'generated-vmt-structured'
            text = (variant / (path + '.vmt')).read_text()
            self.assertEqual(text.count(':action 0'), 5)
            self.assertEqual(text.count('(store '), 8)
            self.assertNotIn('(exists ', text)
            self.assertIn('(select s_lock_5f_msg yb_arg_1)', text)
            with contextlib.redirect_stderr(io.StringIO()):
                for target in (baseline, baseline / 'variant', root / 'mypyvy', variant):
                    with self.assertRaises(SystemExit):
                        main([*args, '--array-updates', 'frames', '--output-dir', str(target)])

    def assert_same_transitions(self, model, encoded):
        # Project the fresh, per-step inputs away before comparing state pairs.
        bindings = [[v, sort] for v, sort in encoded.inputs.items()]
        bindings.extend([flag, 'Bool'] for flag in encoded.selectors)
        trans = encoded.formulas()[1]
        projected = ['exists', bindings, trans] if bindings else trans
        self.assertEqual(check(model, [['xor', model.formulas()[1], projected]]), z3.unsat)
        self.assertEqual(model.formulas()[::2], encoded.formulas()[::2])

    def test_exclusive_selectors_allow_overlapping_actions(self):
        m = Model(properties=['true'])
        m.add('p', [], 'Bool')
        m.actions = [('a', 's_p'), ('b', 's_p'), ('c', 'false'), ('d', 'false'), ('e', 'false')]
        e = encode(m, action_selectors='tagged')
        self.assert_same_transitions(m, e)
        trans = e.formulas()[1]
        for flag in e.selectors[:2]:
            self.assertEqual(check(e, [trans, flag]), z3.sat)
        self.assertEqual(check(e, [trans, *[['not', f] for f in e.selectors]]), z3.unsat)
        self.assertEqual(check(e, [trans, *e.selectors[:2]]), z3.unsat)
        self.assertEqual(check(e, [trans, e.selectors[4]]), z3.unsat)
        plain = encode(m, action_selectors='plain')
        self.assertEqual(e.formulas(), plain.formulas())
        self.assertEqual(e.declarations(), plain.declarations())
        self.assertNotIn(':action', plain.render('test', 'hash'))
        text = e.render('test', 'hash')
        self.assertEqual(text.count(':action 0'), 5)
        self.assertIn('(! yb_pick_0 :action 0)', text)
        self.assertIn('(=> yb_pick_0 action_0)', text)
        self.assertNotIn('yb_pick_0 :next', text)

    def test_zero_and_single_action_with_rigid_symbols(self):
        m = Model(properties=['true'])
        m.add('x', [], 'Bool', rigid=True)
        for actions in ([], [('stutter', 'true')]):
            m.actions = actions
            e = encode(m, action_selectors='tagged')
            self.assert_same_transitions(m, e)
            self.assertEqual(len(e.selectors), len(actions))

    def test_independent_witnesses_and_scope(self):
        m = Model(properties=['s_p'], init=['s_p'], axioms=['s_p'])
        m.add('p', [], 'Bool')
        bs = [['x', 'Bool']]
        dependent = ['forall', [['i', 'Bool']], ['exists', bs, ['=', 'x', 'i']]]
        negative = ['not', ['exists', bs, ['and', 'x', ['not', 'x']]]]
        m.actions = [('step', ['and', ['exists', bs, 'x'], ['exists', bs, ['not', 'x']],
                               dependent, negative])]
        e = encode(m, lift_action_parameters=True, action_selectors='tagged')
        self.assertEqual(len(e.inputs), 2)
        self.assertEqual(e.actions[0][1][-2:], [dependent, negative])
        self.assert_same_transitions(m, e)
        self.assertEqual(check(e, [e.formulas()[1]]), z3.sat)
        self.assertFalse(m.inputs)

    def test_grouped_writes_preserve_guards_and_other_cells(self):
        m = Model(properties=['true'])
        m.add('a', ['Bool', 'Bool'], 'Bool')
        m.add('b', ['Bool'], 'Bool')
        m.add('g', [], 'Bool')
        i, j = 'i', 'j'
        old = read('s_a', [i, j])
        new = read('s_a_next', [i, j])
        cell = ['and', ['=', 'false', j], ['=', i, 'true']]
        frame = ['=', read('s_b', [i]), read('s_b_next', [i])]
        guard = ['=>', i, read('s_b', [j])]
        for rhs in (['ite', cell, 'false', old], ['or', old, cell], ['and', ['not', cell], old]):
            body = ['and', 's_g', ['=', new, rhs], frame, guard]
            m.actions = [('update', ['forall', [[i, 'Bool'], [j, 'Bool']], body])]
            for level in ('frames', 'stores'):
                e = encode(m, array_updates=level)
                result = sexpr(e.formulas()[1])
                self.assertIn('(= s_b_next s_b)', result)
                self.assertEqual(result.count('(store '), 2 if level == 'stores' else 0)
                self.assert_same_transitions(m, e)

    def test_partial_or_index_dependent_updates_remain_intact(self):
        m = Model(properties=['true'])
        m.add('a', ['Int', 'Int'], 'Int')
        old, new = (read(n, ['i', 'j']) for n in ('s_a', 's_a_next'))
        cell = ['and', ['=', 'i', '1'], ['=', 'j', '2']]
        for rhs in (['ite', ['=', 'i', '1'], '3', old], ['ite', cell, 'j', old],
                    ['ite', cell, '3', '0'], ['ite', ['and', ['=', 'i', 'j'], ['=', 'j', '2']], '3', old]):
            body = ['forall', [['i', 'Int'], ['j', 'Int']], ['=', new, rhs]]
            m.actions = [('update', body)]
            self.assertEqual(encode(m, array_updates='stores').actions, m.actions)

    def test_split_update_preserves_guarded_global_and_uncovered_cases(self):
        m = Model(sorts=['Proc'], properties=['true'])
        m.add('a', ['Proc'], 'Int')
        m.add('g', [], 'Int')
        m.add('x', [], 'Proc')
        point = ['=', read('s_a_next', ['s_x']), '1']
        unchanged = ['=', read('s_a_next', ['j']), read('s_a', ['j'])]
        other = ['not', ['=', 'j', 's_x']]
        for guard in (other, ['and', other, ['=', 's_g', '1']]):
            rest = ['forall', [['j', 'Proc']], ['=>', guard, ['and', unchanged, ['=', 's_g_next', '3']]]]
            m.actions = [('step', ['and', point, rest])]
            e = encode(m, array_updates='stores')
            self.assertEqual('(store ' in sexpr(e.formulas()[1]), guard == other)
            self.assert_same_transitions(m, e)
            singleton = '(forall ((p Proc)) (= p s_x))'
            self.assertEqual(check(e, [e.formulas()[1]], [singleton, '(= s_g_next 4)']), z3.sat)


class MypyvyTests(unittest.TestCase):
    def test_frames_and_derived_next_state(self):
        model = mypyvy.convert('''
sort node
mutable relation p(node)
mutable relation untouched(node)
derived relation d(node): forall X:node. d(X) <-> p(X)
init forall X:node. !p(X)
safety forall X:node. !d(X)
transition insert(x:node)
 modifies p
 forall X:node. new(p(X)) <-> (p(X) | X = x)
''')
        init, trans, prop = model.formulas()
        self.assertEqual(check(model, [init, trans]), z3.sat)
        self.assertEqual(check(model, [init, trans, model.shift(prop)]), z3.unsat)
        self.assertEqual(check(model, [trans], ['(not (= s_untouched s_untouched_next))']), z3.unsat)

    def test_missing_property_fails(self):
        model = mypyvy.convert('mutable relation p\ninit !p\ntransition go() modifies p new(p)')
        with self.assertRaises(Unsupported):
            model.render('test', 'hash')

    def test_uppercase_closure_and_shadowing(self):
        model = mypyvy.convert('''
sort node
mutable relation p(node)
init p(X)
safety forall X:node. p(X)
transition noop() = true
''')
        init, _, prop = model.formulas()
        self.assertEqual(check(model, [init, ['not', prop]]), z3.unsat)


class CubicleTests(unittest.TestCase):
    def test_fractional_real_is_not_integer_division(self):
        m = cubicle.convert('var X : real init { X = 0.5 } unsafe { X = 0.0 } transition stay () {}')
        init, _, prop = m.formulas()
        self.assertEqual(check(m, [init]), z3.sat)
        self.assertEqual(check(m, [init, ['not', prop]]), z3.unsat)
        self.assertIn('(to_real 5)', m.render('test', 'hash'))

    def test_simultaneous_and_unconditional_last_case(self):
        m = cubicle.convert('''
var X : int
var Y : int
init { X = 1 && Y = 2 }
unsafe { X = 9 }
transition swap () { X := Y; Y := case | X = 8 : 9 | X = 7 : X }
''')
        init, trans, _ = m.formulas()
        self.assertEqual(check(m, [init, trans], ['(= s_X_next 2)', '(= s_Y_next 1)']), z3.sat)
        self.assertEqual(check(m, [init, trans], ['(not (= s_Y_next 1))']), z3.unsat)

    def test_distinct_parameters(self):
        m = cubicle.convert('''
var X : int
init { X = 0 }
unsafe { X = 1 }
transition go (a b) { X := 1 }
''')
        _, trans, _ = m.formulas()
        singleton = ['(forall ((p Proc)) (= p only))']
        self.assertEqual(check(m, [trans], singleton, ['(declare-fun only () Proc)']), z3.unsat)

    def test_forall_other_excludes_all_parameters(self):
        m = cubicle.convert('''
array A[proc] : bool
init (p) { A[p] = False }
unsafe { False }
transition go (a b)
 requires { forall_other j. A[j] = True }
 { A[a] := True }
''')
        init, trans, _ = m.formulas()
        domain = ['(not (= a b))', '(forall ((p Proc)) (or (= p a) (= p b)))']
        decls = ['(declare-fun a () Proc)', '(declare-fun b () Proc)']
        self.assertEqual(check(m, [init, trans], domain, decls), z3.sat)

    def test_stored_process_outside_selected_domain(self):
        m = cubicle.convert('''
var Home : proc
array Owner[proc] : proc
init (p) { Home <> p && Owner[p] = Home }
unsafe (p) { Owner[p] <> Home }
transition stay () { }
''')
        init, trans, _ = m.formulas()
        self.assertEqual(check(m, [init, trans]), z3.sat)

    def test_enum_exhaustive_and_nondeterminism(self):
        m = cubicle.convert('''
type color = Red | Blue
var X : color
var Y : int
init { X = Red && Y = 3 }
unsafe { Y = 0 }
transition choose () { X := ? }
''')
        init, trans, _ = m.formulas()
        self.assertEqual(check(m, [init, trans], ['(= s_X_next s_Blue)']), z3.sat)
        self.assertEqual(check(m, [init, trans], ['(not (= s_Y_next 3))']), z3.unsat)
        self.assertEqual(check(m, [init, trans], ['(not (= s_X_next s_Red))', '(not (= s_X_next s_Blue))']), z3.unsat)


class MCMTTests(unittest.TestCase):
    def test_first_case_ignores_guard_and_global_is_scalar(self):
        m = mcmt.convert('''
:local a int
:global g int
:initial
:var j
:cnj (= a[j] 0) (= g[j] 4)
:unsafe
:var j
:cnj (= a[j] 2)
:transition
:var x
:var j
:guard
:numcases 2
:case false
:val 1
:val 5
:case
:val a[j]
:val 5
''')
        init, trans, _ = m.formulas()
        self.assertEqual(check(m, [init, trans]), z3.sat)
        self.assertEqual(check(m, [init, trans], ['(not (= s_g_next 5))']), z3.unsat)
        self.assertEqual(check(m, [init, trans], ['(forall ((p Proc)) (= (select s_a_next p) 0))']), z3.unsat)

    def test_uncovered_cases_are_havoc_not_frames(self):
        m = mcmt.convert('''
:local a int
:initial
:var j
:cnj (= a[j] 0)
:unsafe
:var j
:cnj (= a[j] 1)
:transition
:var j
:guard
:numcases 1
:case false
:val 9
''')
        init, trans, _ = m.formulas()
        self.assertEqual(check(m, [init, trans], ['(forall ((p Proc)) (= (select s_a_next p) 1))']), z3.sat)

    def test_parameter_aliasing_and_disjunctive_uguards(self):
        m = mcmt.convert('''
:local a int
:initial
:var j
:cnj (= a[j] 0)
:unsafe
:var x
:var y
:cnj (= a[x] 1) (= a[y] 1)
:transition
:var x
:var y
:var j
:guard (= x y)
:uguard false
:uguard true
:numcases 1
:case
:val 1
''')
        init, trans, _ = m.formulas()
        self.assertEqual(check(m, [init, trans]), z3.sat)

    def test_semantic_comment_range_has_nonempty_initial_state(self):
        m = mcmt.convert('''
:comment index_arrays ptr
:comment index_arrays_extra ptr -1
:local ptr int
:initial
:var j
:cnj (= ptr[j] -1)
:unsafe
:var j
:cnj (= ptr[j] -2)
:transition
:var j
:guard
:numcases 1
:case
:val ptr[j]
''')
        init, _, _ = m.formulas()
        self.assertEqual(check(m, [init]), z3.sat)
        self.assertEqual(check(m, [init], ['(exists ((p Proc)) (< (select s__5f__5f_index_5f_rank p) 0))']), z3.unsat)


class IvyTests(unittest.TestCase):
    def test_per_step_auxiliary_and_omitted_frame(self):
        m = ivy_vmt.convert('''
(declare-fun __p () Bool)
(declare-fun p () Bool)
(declare-fun __q () Bool)
(declare-fun q () Bool)
(declare-fun temp () Bool)
(define-fun .p () Bool (! __p :next p))
(define-fun .q () Bool (! __q :next q))
(define-fun .init () Bool (! (and (not __p) __q) :init true))
(define-fun .prop () Bool (! __q :invar-property 0))
(define-fun .a () Bool (! (and (= temp __p) (= p (not temp))) :action flip))
''')
        init, trans, _ = m.formulas()
        self.assertEqual(check(m, [init, trans]), z3.sat)
        self.assertEqual(check(m, [init, trans], ['(not s__5f__5f_q_next)']), z3.unsat)
        mapping, declarations = {}, []
        for n, s in m.symbols.items():
            mapping[safe(n)] = safe(n) + '_next'
            mapping[safe(n) + '_next'] = safe(n) + '_step2'
            declarations.append(sexpr(['declare-fun', safe(n) + '_step2', [], s.sort]))
        self.assertEqual(check(m, [init, trans, subst(trans, mapping)], declarations=declarations), z3.sat)

    def test_multisig_slice_update_and_uninitialized_expired(self):
        m = ivy.convert((CORPUS / 'ivybench/multisig/ivy/multisig-all_simple.ivy').read_text())
        init, _, _ = m.formulas()
        self.assertEqual(check(m, [init], ['(forall ((d s_deadline)) (select s_expired d))']), z3.sat)
        self.assertEqual(check(m, [init], ['(forall ((d s_deadline)) (not (select s_expired d)))']), z3.sat)
        # Under all-false expired, cancel cannot run; expire can change expired.
        cancel = dict(m.actions)['cancel']
        expire = dict(m.actions)['expire']
        all_false = '(forall ((d s_deadline)) (not (select s_expired d)))'
        self.assertEqual(check(m, [cancel], [all_false]), z3.unsat)
        self.assertEqual(check(m, [expire], [all_false]), z3.sat)
        propose = dict(m.actions)['propose']
        self.assertEqual(propose[0], 'exists')
        params = [v for v, _ in propose[1]]
        decls = [sexpr(['declare-fun', v, [], ty]) for v, ty in propose[1]]
        decls += ['(declare-fun another () s_destination)', '(declare-fun sig0 () s_signature)']
        k, v, d = params
        target = m.ref('sig', [k, v, d, 'sig0'], 1)
        self.assertEqual(check(m, [propose[2], target], declarations=decls), z3.unsat)
        before = m.ref('sig', ['another', v, d, 'sig0'])
        after = m.ref('sig', ['another', v, d, 'sig0'], 1)
        self.assertEqual(check(m, [propose[2], ['not', ['=', before, after]]],
                               [f'(not (= another {k}))'], decls), z3.unsat)


if __name__ == '__main__':
    unittest.main()
