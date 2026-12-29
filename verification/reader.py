"""Build the offline reader from Lean's own source ranges and references."""

import argparse
import json
import re
from pathlib import Path

from locations import SECTIONS


ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / '.lake/build/lib/lean'
PAPER = 'Quantum.Paper.'

# The order here is the reading order in Challenge.lean. Each entry must resolve
# to a checked theorem, and every theorem in that file must be listed.
CHAPTERS = {
    'Channel geometry': {'height_recursion': 'The height recursion'},
    'Theorem 1 · Classification': {
        'theorem1': 'The three error laws',
        'theorem1_spans': 'Invariance under a change of Kraus family',
        'theorem1_parallel': 'The parallel bound',
        'theorem1_sharp': 'A sharp pair at every height',
        'one_call_power': 'The one-call power law',
        'error_sandwich': 'Overlap and error at a finite budget',
    },
    'Theorem 2 · Sharing': {
        'backward_rule': 'The backward iteration',
        'perfect_at_budget': 'Perfect discrimination at a finite budget',
        'cutoff_formula': 'The sharing cutoff',
        'theorem2': 'The fast regime',
        'theorem2_infinite': 'Infinite height',
        'theorem2_exponential': 'At and above the cutoff',
        'replacement': 'Common replacement noise',
        'qutrit_transition': 'Four receivers versus five',
    },
    'Detector and capacity': {
        'common_mass_jump': 'A discontinuity at zero',
        'one_qubit': 'One qubit attains the optimum',
        'balanced_rate': 'Repeated squaring and the leading coefficient',
        'phase_capacity': 'Phase-flip capacity',
        'capacity_reversal': 'The reversal of the capacity ordering',
    },
    'Intermediate evidence': {
        'record_penalty': 'The cost of a readable record',
        'zero_evidence': 'Zero evidence at optimality',
        'restart_after_loss': 'Restart after an announced loss',
        'final_sign_flip': 'A hidden flip of the last sign',
    },
    'Two calls': {
        'two_call_errors': 'Coherent and classical storage',
        'two_call_parallel': 'Entangled parallel probes',
        'two_call_frontier': 'The backup curve at arbitrary weights',
        'backup_at_eighty_percent': 'An 80% backup',
        'announced_loss': 'Loss in one trial out of nine',
        'trial_predictions': 'The independent-trial calculation',
    },
    'Batched queries': {
        'fixed_schedule': 'A prescribed schedule',
        'batch_law': 'The finite remainder for k batches',
    },
}


def printed_statements():
    groups = {}
    for line in (ROOT / 'verification/Statements.lean').read_text().splitlines():
        if line.startswith('/-! ## '):
            section = line[7:-3]
            groups[section] = []
        if line.startswith('#check '):
            groups[section].append('Quantum.' + line[7:])
    text = (ROOT / 'logs/statements.txt').read_text().strip()
    blocks = re.split(r'\n(?=Quantum\.)', text)
    signatures = {b.split()[0]: b for b in blocks}
    names = [n for group in groups.values() for n in group]
    if names != list(signatures) or len(blocks) != len(names):
        raise ValueError('Rerun verify.sh to refresh the statement log')
    return groups, signatures


def sources():
    # LSP positions are zero-based UTF-16 offsets, exactly as in browser strings.
    files, symbols, refs = {}, {}, {}
    paths = [ROOT / 'Challenge.lean', *sorted((ROOT / 'Quantum').rglob('*.lean'))]
    for path in paths:
        rel = path.relative_to(ROOT)
        index = BUILD / rel.with_suffix('.ilean')
        data = json.loads(index.read_text())
        if data['module'] != '.'.join(rel.with_suffix('').parts):
            raise ValueError(f'Module name mismatch for {rel}')
        lines = path.read_text().splitlines()
        files[str(rel)] = lines
        for name, pos in data['decls'].items():
            if not name.startswith('Quantum.') or pos[4] >= len(lines):
                continue
            symbols[name] = [str(rel), pos[0], pos[2], pos[4]]
        for encoded, addresses in data['references'].items():
            ref = json.loads(encoded).get('c', {}).get('n', '')
            if not ref.startswith('Quantum.'):
                continue
            for row, col, end_row, end_col, *_ in addresses['usages']:
                if row == end_row and col < end_col:
                    refs.setdefault(str(rel), {}).setdefault(row, []).append([col, end_col, ref])
    # Constructors and projections live on the parent inductive or structure.
    for rows in refs.values():
        for row, spans in rows.items():
            linked = []
            for a, b, target in sorted(spans, key=lambda s: (s[0], -s[1])):
                while target not in symbols and '.' in target:
                    target = target.rsplit('.', 1)[0]
                if target in symbols and (not linked or a >= linked[-1][1]):
                    linked.append([a, b, target])
            rows[row] = linked
    return files, symbols, refs


PDF = 'paper/Quantum_Discrimination_and_Memory.pdf'


def paper_locations(symbols, papers, aux=None):
    sections, by_name, pages = {}, {}, {}
    for title, rows in SECTIONS.items():
        sections[title] = []
        for label, page, subject, names, note in rows:
            if label in pages or not 1 <= page <= 26:
                raise ValueError(f'Invalid or duplicate location {label}, p. {page}')
            pages[label] = page
            targets = ['Quantum.' + item for item in names.split()]
            if (not targets) != (label in {'A.5', 'A.6'}):
                raise ValueError(f'Unexpected formal scope for {label}')
            for name in targets:
                if name not in symbols:
                    raise ValueError(f'{label} refers to missing Lean declaration {name}')
                by_name.setdefault(name, []).append((label, page))
            sections[title].append(dict(label=label, page=page, subject=subject,
                                        targets=targets, note=note))
    missing = set(papers) - by_name.keys()
    if missing:
        raise ValueError(f'Missing manuscript references for {sorted(missing)}')
    expected = {f'({prefix}{i})' for prefix, n in [('', 11), ('A', 7), ('B', 9), ('C', 11)]
                for i in range(1, n+1)}
    actual = {s for s in pages if s.startswith('(')}
    if actual != expected:
        raise ValueError(f'Equation index differs from the final numbering: {actual ^ expected}')
    if aux:
        found = {}
        for kind, number, page in re.findall(
                r'\\newlabel\{(eq|fig|app|thm):[^}]+\}\{\{([^}]+)\}\{(\d+)\}', aux.read_text()):
            if kind == 'app' and '.' not in number:
                continue
            label = {'app': number, 'eq': f'({number})', 'fig': f'Fig. {number}',
                     'thm': f'Theorem {number}'}[kind]
            if label in found:
                raise ValueError(f'Duplicate LaTeX label number {label}')
            found[label] = int(page)
        # (C6) repeats (11) without a LaTeX label.
        indexed = {s: p for s, p in pages.items()
                   if re.fullmatch(r'\([A-C]?\d+\)|[A-C]\.\d+|Fig\. \d+|Theorem [12]', s)}
        if '(C6)' not in found:
            del indexed['(C6)']
        if found.keys() != indexed.keys():
            raise ValueError(f'LaTeX labels differ from the index: {sorted(found.keys() ^ indexed.keys())}')
        print(f'PASS. {len(found)} numbered LaTeX labels agree with {aux.name}.')
        for label, page in indexed.items():
            if found[label] != page:
                print(f'Layout difference for {label}: bundled PDF p. {page}, local build p. {found[label]}.')
    return sections, by_name


def equations(sections, symbols):
    out = ['# Equation index', '',
           f'[Paper](../{PDF}) · [Notation](PaperMap.md) · '
           '[Theorem types](Statements.md) · [Offline reader](../Read.html)', '',
           'Page numbers refer to the PDF. Rows A.5 and A.6 link to the proofs in the paper.', '']
    for i, section in enumerate(sections):
        out.append(f'- [{section}](#part-{i})')
    for i, (section, rows) in enumerate(sections.items()):
        out.extend(['', f'<a id="part-{i}"></a>', '', '## ' + section, '',
                    '| Paper | Result | Lean source |', '| --- | --- | --- |'])
        for row in rows:
            pg = row['page']
            page = f"[{row['label']} · p. {pg}](../{PDF}#page={pg})"
            links = []
            for target in row['targets']:
                path, _, _, line = symbols[target]
                links.append(f'[{target[8:]}](../{path}#L{line+1})')
            sources = '<br>'.join(links) or '—'
            out.append(f"| {page} | **{row['subject']}**. {row['note']} | {sources} |")
    return '\n'.join(out) + '\n'


def catalogue(groups, signatures, symbols, by_name):
    out = ['# Statements checked by Lean', '',
           '[Equation index](Equations.md) · [Notation](PaperMap.md) · [Challenge](../Challenge.lean) · '
           '[Offline reader](../Read.html)', '',
           'The types below include section variables. Each heading links to the declaration.', '']
    for number, title in enumerate(groups, 1):
        out.append(f'- [{title}](#group-{number})')
    for number, (title, names) in enumerate(groups.items(), 1):
        out.extend(['', f'<a id="group-{number}"></a>', '', '## ' + title, ''])
        for name in names:
            path, _, _, row = symbols[name]
            out.extend([f'### [{name[8:]}](../{path}#L{row+1})', ''])
            if name in by_name:
                out.extend([' · '.join(f'[{label}, p. {pg}](../{PDF}#page={pg})'
                                      for label, pg in by_name[name]), ''])
            out.extend(['```lean', signatures[name], '```', ''])
    return '\n'.join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Fail if the generated files have changed')
    parser.add_argument('--aux', type=Path, help='Check equation, figure and subsection pages against main.aux')
    args = parser.parse_args()
    groups, signatures = printed_statements()
    files, symbols, refs = sources()
    missing = signatures.keys() - symbols.keys()
    if missing:
        raise ValueError(f'Statements without source locations: {sorted(missing)}')
    papers = [PAPER + n for chapter in CHAPTERS.values() for n in chapter]
    declared = [PAPER + line.split()[1] for line in files['Challenge.lean'] if line.startswith('theorem ')]
    if papers != declared or papers != groups['Paper statements']:
        raise ValueError('The reader, Challenge and Statements must list the same paper theorems in order')
    locations, by_name = paper_locations(symbols, papers, args.aux)
    payload = dict(locations=locations, pdf=PDF, files=files, symbols=symbols, refs=refs, signatures=signatures,
                   groups=groups, chapters=CHAPTERS)
    data = json.dumps(payload, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')
    template = (ROOT / 'verification/reader.html').read_text()
    results = {'Read.html': template.replace('/*LEAN_INDEX*/', data),
               'docs/Statements.md': catalogue(groups, signatures, symbols, by_name),
               'docs/Equations.md': equations(locations, symbols)}
    for name, result in results.items():
        path = ROOT / name
        if args.check:
            if not path.exists() or path.read_text() != result:
                raise ValueError(f'Regenerate {name} with python3 verification/reader.py')
        else:
            path.write_text(result)
    print(f'PASS. {len(papers)} paper theorems, {len(signatures)} signatures, '
          f'{len(symbols)} indexed source declarations and {sum(map(len, locations.values()))} paper locations.')


if __name__ == '__main__':
    main()
