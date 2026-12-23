"""Offline audit of the authored Lean modules. Run with Python 3.10+ in the project."""
from pathlib import Path
import argparse
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
BAN = re.compile(r'\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx)\b')
GROUPS = {
    'Defs': 'Graphs, paths, replacement and extremal quantities',
    'PrivatePath': 'Private paths and the minimum-size identity',
    'ShortestAug': 'Shortest repair, exposed sets, surplus and sharpness',
    'Layers': 'Search in the layered construction',
    'Reduced': 'Reduction to the ordinary rows and columns',
    'Witness': 'Bijections, costs and the two outcomes',
    'MainConstruction': 'Padded matrices, order and the main theorem',
    'VaryingGap': 'Arbitrary requested deficiency',
    'Subdivision': 'Incidence graphs, perfect codes and degree restrictions',
    'ColorClasses': 'Raw colors, representatives and the matching correspondence',
    'BColoring': 'The one-extra-color reduction and isolated rows',
    'Bounds': 'Search counts, cutoff and scaling',
    'Consequences': 'Connectedness, sizes and explicit witnesses',
}
DECL = re.compile(r'^(?:@\[.*?\]\s+)?(?:theorem|lemma)\s+(\S+)')

def fail(s):
    raise SystemExit(s)

def index():
    paths = [p for p in ROOT.rglob('*.lean') if '.lake' not in p.relative_to(ROOT).parts and 'Frontiers' not in p.relative_to(ROOT).parts]
    if {p.relative_to(ROOT).as_posix() for p in paths} - {k+'.lean' for k in [*GROUPS,'Verify']}:
        fail('Unindexed source file. Update GROUPS first.')
    for p in paths:
        for n,line in enumerate(p.read_text(encoding='utf-8').splitlines(),1):
            if BAN.search(line):
                fail(f'Forbidden token at {p.name} line {n}')
    print('Authored Lean files checked (excluding .lake):',len(paths))
    print('Forbidden whole tokens (including sorry, admit, axiom, unsafe, implemented_by): 0')
    items = []
    for name in GROUPS:
        stack = []
        src = (ROOT / (name+'.lean')).read_text(encoding='utf8').splitlines()
        for i,line in enumerate(src,1):
            if line.startswith('namespace '):
                stack.append(line.split()[1])
            if line.startswith('end ') and stack and line.split()[1] == stack[-1]:
                stack.pop()
            m = DECL.match(line)
            if m:
                full = '.'.join(stack+[m.group(1)])
                items.append((name,i,full))
            elif re.search(r'\b(theorem|lemma)\b',line) and not (
                line.startswith(('--','/-')) or ' theorem ' not in line.lower()
            ):
                fail(f'Check declaration syntax at {name}:{i}')
        if stack:
            fail(f'Unclosed namespace in {name}')
    if len({t[2] for t in items}) != len(items):
        fail('Duplicate declaration')
    return items

def render(items):
    lines = ['module']+['import '+name for name in GROUPS]
    lines += ['', '/- Every authored theorem, grouped by manuscript topic. -/',
              'set_option pp.universes false', '']
    for name,section in GROUPS.items():
        lines += ['/- '+section+' -/']
        lines += ['#check '+t for f,_,t in items if f==name]
        lines += ['']
    lines += ['/- Kernel dependency report -/']
    lines += ['#print axioms '+t for _,_,t in items]
    return '\n'.join(lines)+'\n'

def run(args, path):
    print('Running',' '.join(args),flush=True)
    r = subprocess.run(args,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out = r.stdout.decode('utf-8').replace('\r\n','\n')
    (ROOT/path).write_text(out,encoding='utf8')
    if r.returncode or re.search(r'(?im)\b(?:error|warning):',out):
        fail('See '+path+' for compiler diagnostics.')
    return out

def verify(items):
    run(['lake','build'],'build.log')
    out = run(['lake','env','lean','Verify.lean'],'verification.log')
    proofs = {}
    record = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    for m in record.finditer(out):
        name, raw = m.groups()
        deps = {s.strip() for s in (raw or '').split(',') if s.strip()}
        if name in proofs or not deps <= ALLOWED:
            fail('Unexpected proof dependencies or repeated entry for '+name+': '+repr(deps))
        proofs[name]=deps
    expected = {t for _,_,t in items}
    if proofs.keys() != expected:
        fail('Missing or unrecognized axiom output: '+str(sorted(expected ^ proofs.keys())[:12]))
    print('lake build passed, no diagnostics.')
    print('Declarations verified:',len(items))
    print('Union of dependencies:', ', '.join(sorted(set().union(*proofs.values()))))
    print('Unapproved dependencies: 0')
    lines = ['# Lean declaration index','',
             'Each link opens the source declaration. The final column lists its transitive primitive dependencies.','']
    for name,section in GROUPS.items():
        lines += ['## '+section,'','| Declaration | Source | Dependencies |','|---|---|---|']
        for file,n,t in items:
            if file==name:
                ds = ', '.join(sorted(proofs[t])) or 'None'
                lines.append(f'| `{t}` | [{file}.lean, line {n}]({file}.lean#L{n}) | {ds} |')
        lines.append('')
    (ROOT/'INDEX.md').write_text('\n'.join(lines),encoding='utf8')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--generate', action='store_true', help='regenerate Verify.lean after editing the sources')
    opts=parser.parse_args()
    items=index()
    path=ROOT/'Verify.lean'
    if opts.generate:
        path.write_text(render(items),encoding='utf8')
        print('Generated checks for',len(items),'theorems.')
    else:
        if path.read_text(encoding='utf8')!=render(items):
            fail('Verify.lean is stale. Regenerate and review it before auditing.')
        verify(items)
