#!/usr/bin/env python3
"""Verify the isolated research package. No model/network requests or source-tree outputs."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

PIN = '0df444a360eaa60ab8c11dca51a86af692955474'
TOOLCHAIN = 'leanprover/lean4:v4.33.1'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def comments_removed(s):
    # Lean block comments nest. Preserve line boundaries for diagnostics.
    out = []; i = depth = 0
    while i < len(s):
        if s.startswith('/-', i): depth += 1; i += 2
        elif depth and s.startswith('-/', i): depth -= 1; i += 2
        elif depth:
            if s[i] == '\n': out.append('\n')
            i += 1
        elif s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j
        else: out.append(s[i]); i += 1
    return ''.join(out)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--mathlib', required=True, type=Path)
    ap.add_argument('--jobs', type=int, default=2)
    args = ap.parse_args()
    here = Path(__file__).resolve().parent
    ml = args.mathlib.resolve()
    lake = shutil.which('lake')
    if not lake: raise SystemExit('lake is required on PATH')
    commit = subprocess.check_output(['git', '-C', str(ml), 'rev-parse', 'HEAD'], text=True).strip()
    if commit != PIN: raise SystemExit('Mathlib commit mismatch: ' + commit)
    if (ml/'lean-toolchain').read_text().strip() != TOOLCHAIN:
        raise SystemExit('Mathlib lean-toolchain mismatch')
    version = subprocess.check_output([lake, 'env', 'lean', '--version'], cwd=ml, text=True).strip()
    if 'version 4.33.1,' not in version: raise SystemExit('Lean version mismatch: ' + version)
    inventory = json.loads((here/'inventory.json').read_text())['modules']
    records = {x['module']: x for x in inventory}
    if len(records) != len(inventory): raise SystemExit('Duplicate module names')
    tmp = Path(tempfile.mkdtemp(prefix='newmath-discrete-adc-verify-'))
    src = tmp/'src'; build = tmp/'build'; logs = tmp/'logs'
    for d in [src, build, logs]: d.mkdir()
    for x in inventory:
        f = here/x['file']; data = f.read_bytes()
        if hashlib.sha256(data).hexdigest() != x['sha256']:
            raise SystemExit('Source hash mismatch: ' + x['file'])
        code = comments_removed(data.decode())
        if re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\b|^\s*(#eval|#run|initialize|unsafe)\b', code, re.M):
            raise SystemExit('Disallowed proof/execution token: ' + x['file'])
        target = src/Path(*x['module'].split('.')).with_suffix('.lean')
        target.parent.mkdir(parents=True, exist_ok=True); target.write_bytes(data)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build) + os.pathsep + env.get('LEAN_PATH', '')
    passed = {}; failed = {}; pending = dict(records)
    def verify(x):
        module = x['module']; f = src/Path(*module.split('.')).with_suffix('.lean')
        output = build/Path(*module.split('.')).with_suffix('.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lake, 'env', 'lean', '--root='+str(src), '-o', str(output), str(f)]
        r = subprocess.run(cmd, cwd=ml, env=env, capture_output=True, text=True)
        text = r.stdout+r.stderr
        # Audit prior dependency explicitly; its original file has no audit commands.
        if r.returncode == 0 and x['prior']:
            audit = src/'AuditPrior.lean'
            audit.write_text('import '+module+'\n#print axioms Mathmatica.PeriodDoubling.minimalPeriod_periodTwoPos\n')
            a = subprocess.run([lake, 'env', 'lean', '--root='+str(src), str(audit)], cwd=ml, env=env, capture_output=True, text=True)
            text += a.stdout+a.stderr
            if a.returncode: r.returncode = a.returncode
        path = logs/(module.replace('.', '_')+'.log'); path.write_text(text)
        axiom_sets = [{a.strip() for a in s.split(',') if a.strip()}
                      for s in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', text, re.S)]
        axioms = sorted(set().union(*axiom_sets)) if axiom_sets else []
        ok = r.returncode == 0 and all(s <= ALLOWED_AXIOMS for s in axiom_sets)
        result = dict(x, status='passed', axioms=axioms, audit_count=len(axiom_sets), log=str(path))
        return module, ok, result, {'exit_code':r.returncode,'log':str(path),'axioms':axioms}
    while pending:
        ready = [x for x in pending.values() if all(d in passed for d in x['local_dependencies'])]
        if not ready:
            for name, x in pending.items(): failed[name]={'reason':'failed/cyclic local dependency','dependencies':x['local_dependencies']}
            break
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1,args.jobs)) as pool:
            for name, ok, result, error in pool.map(verify, ready):
                del pending[name]
                if ok: passed[name] = result
                else: failed[name] = error
                print(('PASS ' if ok else 'FAIL ')+name, flush=True)
    data_check = subprocess.run([sys.executable, str(here/'support/generate_phase91.py'), str(here/'support/cells91.json')], capture_output=True, text=True)
    generator_match = data_check.returncode == 0 and data_check.stdout == (here/'verified/WoomouPhase91.lean').read_text()
    # Only passed Lean items enter this manifest. Failed/unfinished files never do.
    manifest = {'mathlib_commit':PIN,'lean_toolchain':TOOLCHAIN,'lean_version':version,
                'entries':[passed[k] for k in sorted(passed)]}
    (tmp/'manifest.json').write_text(json.dumps(manifest, indent=2))
    report = {'expected':len(inventory),'passed':len(passed),'failed':failed,
              'generator_exact_reproduction':generator_match,'output_directory':str(tmp),'api_requests':0}
    (tmp/'verification-summary.json').write_text(json.dumps(report,indent=2))
    print(json.dumps(report,ensure_ascii=False), flush=True)
    return 0 if not failed and len(passed)==len(inventory) and generator_match else 1

if __name__ == '__main__': sys.exit(main())
