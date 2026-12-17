#!/usr/bin/env python3
"""Emit local Coq witness files. The fixed conclusions are in formal/large/Range.v."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.large import ROOT, boards, witnesses

INTRO = """From Coq Require Import List ZArith Bool Lia.
Require Import LargeGrid Hints.
Import ListNotations.
Local Open Scope Z_scope.
"""


def coq_list(items, width):
    lines = ['; '.join(items[i:i+width]) for i in range(0, len(items), width)]
    return '[\n  '+';\n  '.join(lines)+']'


def entry(n, dots):
    # Pack two zero-based one-byte indices per site, first column in the
    # least significant bytes. The Coq checker verifies every hinted pair.
    if len(dots) > 256:
        raise ValueError('A dot index needs more than one byte')
    rows = witnesses(n, dots)
    codes = ['0x'+''.join(f'{j:02x}{i:02x}' for i, j in reversed(row))+'%N' for row in rows]
    coords = coq_list([f'({x},{y})' for x, y in dots], 7)
    return f"""
Definition dots{n} : list point := {coords}.
Definition hints{n} : list N := {coq_list(codes, 1)}.
Theorem example{n} : length dots{n} = {len(dots)}%nat /\\ complete {n} dots{n}.
Proof.
  split. reflexivity. apply (checked_complete _ _ hints{n}); vm_compute; reflexivity.
Qed.
Lemma bound{n} : upper {n}.
Proof.
  destruct example{n} as [L C].
  apply (size_bound _ _ _ L C). lia.
Qed.
"""


def emit(path, data):
    names = []
    sides = sorted(data)
    # Split the sources to keep memory use low and the progress visible.
    for start in range(0, len(sides), 6):
        batch = sides[start:start+6]
        name = f'Batch{batch[0]}'
        names.append(name)
        body = INTRO+''.join(entry(n, data[n]) for n in batch)
        (path/f'{name}.v').write_text(body, encoding='utf-8')

    proof = ['From Coq Require Import List.', 'Require Export LargeGrid '+' '.join(names)+'.',
             f'Theorem all_examples : Forall upper (seq {sides[0]} {len(sides)}).', 'Proof.']
    proof.extend(f'  constructor. exact bound{n}.' for n in sides)
    proof.extend(['  constructor.', 'Qed.', ''])
    (path/'Verified.v').write_text('\n'.join(proof), encoding='utf-8')
    (path/'batches').write_text('\n'.join(names)+'\n', encoding='utf-8')


if __name__ == '__main__':
    dest = ROOT / 'build' / 'large'
    dest.mkdir(parents=True, exist_ok=True)
    emit(dest, boards())
