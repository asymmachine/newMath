#!/usr/bin/env python3
"""Read-only pinned-Mathlib replay. All Lean outputs live in a fresh temporary directory."""
import argparse,hashlib,json,os,re,shutil,subprocess,sys,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
PIN='0df444a360eaa60ab8c11dca51a86af692955474'
ALLOW={'propext','Classical.choice','Quot.sound'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--mathlib',default=os.environ.get('MATHLIB_DIR'));ap.add_argument('--lean',default=os.environ.get('LEAN_BIN') or shutil.which('lean'));ap.add_argument('--report');ap.add_argument('--keep-temp',action='store_true');ap.add_argument('--candidate',action='append',default=[],help='Explicit unfinished relative path; diagnostic only, never promoted to verified');ap.add_argument('--only',action='append',default=[],help='Stem or relative verified path; repeatable');ap.add_argument('--check-hashes-only',action='store_true');args=ap.parse_args()
 sums=json.loads((ROOT/'sha256-manifest.json').read_text())
 bad=[n for n,h in sums.items()if not (ROOT/n).is_file()or sha(ROOT/n)!=h]
 if bad:raise SystemExit('SHA256 mismatch: '+', '.join(bad))
 if args.check_hashes_only:print(json.dumps({'hashes_checked':len(sums),'ok':True}));return 0
 if not args.mathlib or not args.lean:ap.error('Provide --mathlib (or MATHLIB_DIR), and a pinned lean executable via PATH/--lean/LEAN_BIN')
 ml=Path(args.mathlib).expanduser().resolve();lean=args.lean
 commit=subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD'],text=True).strip()
 if commit!=PIN:raise SystemExit('Mathlib pin mismatch: '+commit+'; expected '+PIN)
 version=subprocess.check_output([lean,'--version'],cwd=ml,text=True).strip()
 if not re.search(r'version\s+4\.33\.1(?:[,\s)]|$)',version):raise SystemExit('Lean pin mismatch: '+version)
 lib=ml/'.lake/build/lib/lean'
 if not (lib/'Mathlib.olean').exists():raise SystemExit('Full pinned Mathlib cache missing; fetch it separately before running this read-only validator')
 paths=[lib]
 for p in sorted((ml/'.lake/packages').iterdir()):
  b=p/'.lake/build/lib/lean'
  if b.is_dir():paths.append(b)
 work=Path(tempfile.mkdtemp(prefix='newmath-control-rg-'));env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work]+paths)))
 report={'lean':version,'mathlib_commit':commit,'temporary_outputs':str(work),'passed':[],'failed':[],'prior_dependencies':[]}
 def compile_file(source,dest,targets=()):
  dest=work/dest;dest.parent.mkdir(parents=True,exist_ok=True)
  dest.write_text((ROOT/source).read_text()+'\n'+'\n'.join('#print axioms '+x for x in targets)+'\n')
  log=dest.with_suffix('.log')
  with log.open('w')as f:p=subprocess.run([lean,'-R',str(work),'-o',str(dest.with_suffix('.olean')),str(dest)],cwd=ml,env=env,stdout=f,stderr=subprocess.STDOUT)
  output=log.read_text(errors='replace');axioms=set()
  for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',output,re.S):axioms.update(x.strip()for x in group.split(',')if x.strip())
  return p.returncode,axioms,str(log)
 try:
  deps=json.loads((ROOT/'dependencies.json').read_text())['staging_order']
  for dep in deps:
   rc,ax,log=compile_file(dep['source'],dep['module'].replace('.','/')+'.lean')
   report['prior_dependencies'].append({**dep,'compiler_exit':rc,'log':log})
   if rc:report['failed'].append({'dependency':dep['module'],'compiler_exit':rc,'log':log});break
  if not report['failed']:
   records=json.loads((ROOT/'verified/manifest.json').read_text())['artifacts']
   if args.candidate:
    records=[]
    for name in args.candidate:
     candidate=(ROOT/name).resolve()
     if (ROOT/'unfinished').resolve() not in candidate.parents:raise SystemExit('Candidate must be under unfinished/')
     records.append({'path':str(candidate.relative_to(ROOT)),'axiom_targets':[],'kind':'UNFINISHED_DIAGNOSTIC_NOT_VERIFIED'})
    report['candidate_results']=[]
   for item in records:
    source=item['path']
    if args.only and not any(x==Path(source).stem or x==source for x in args.only):continue
    rc,ax,log=compile_file(source,'Checks/'+Path(source).name,item['axiom_targets'])
    result={'path':source,'sha256':sha(ROOT/source),'compiler_exit':rc,'axioms':sorted(ax),'log':log,'kind':item['kind']}
    if args.candidate:
     result['verified']=False;report['candidate_results'].append(result)
     if rc:report['failed'].append(result)
     print('CANDIDATE '+source+' exit='+str(rc),flush=True)
    elif rc==0 and ax<=ALLOW:report['passed'].append(result);print('PASS '+source,flush=True)
    else:report['failed'].append(result);print('FAIL '+source,flush=True)
  report['ok']=not report['failed'];report['passed_count']=len(report['passed']);report['failed_count']=len(report['failed'])
  if args.report:
   p=Path(args.report).expanduser().resolve();p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(report,indent=2))
  print(json.dumps(report,indent=2));return 0 if report['ok']else 1
 finally:
  if not args.keep_temp:shutil.rmtree(work)
if __name__=='__main__':sys.exit(main())
