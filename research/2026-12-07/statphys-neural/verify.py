#!/usr/bin/env python3
"""Recheck the explicitly supported verified modules; never call a model/network API."""
import argparse, pathlib, tempfile, subprocess, os, shutil, json, hashlib
p=argparse.ArgumentParser();p.add_argument('--mathlib',type=pathlib.Path,required=True);p.add_argument('--lake',default='lake');a=p.parse_args()
root=pathlib.Path(__file__).resolve().parent/'verified'
version=subprocess.check_output([a.lake,'env','lean','--version'],cwd=a.mathlib,text=True).strip()
if '4.33.1' not in version:raise SystemExit('Requires independent Lean 4.33.1 environment; do not change newMath root pin')
work=pathlib.Path(tempfile.mkdtemp(prefix='statphys-neural-check-'));shutil.copytree(root,work/'src');src=work/'src';lib=work/'lib';lib.mkdir();(lib/'Mathmatica').mkdir()
base=subprocess.check_output([a.lake,'env','printenv','LEAN_PATH'],cwd=a.mathlib,text=True).strip();env=os.environ.copy();env['LEAN_PATH']=str(lib)+os.pathsep+base
names=['SoftmaxJacobian','GaussianAttentionMoment','SoftmaxAndLossVerified','Mathmatica/RGUniversality','Mathmatica/IsingDecimation','Mathmatica/IsingRGUniversality'];seen={hashlib.sha256((src/(n+'.lean')).read_bytes()).hexdigest() for n in names};names += [str(x.relative_to(src).with_suffix('')) for x in sorted((src/'standalone').glob('*.lean')) if hashlib.sha256(x.read_bytes()).hexdigest() not in seen];records=[]
for name in names:
 f=src/(name+'.lean');(lib/pathlib.Path(name).parent).mkdir(parents=True,exist_ok=True);result=subprocess.run([a.lake,'env','lean','--root='+str(src),'-o',str(lib/(name+'.olean')),str(f)],cwd=a.mathlib,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 log=work/(name.replace('/','-')+'.log');log.write_text(result.stdout);records.append({'module':name,'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'exit_code':result.returncode,'log':str(log)})
 if result.returncode:break
receipt={'lean':version,'records':records};(work/'receipt.json').write_text(json.dumps(receipt,indent=2));print(json.dumps({'output':str(work),**receipt},indent=2));raise SystemExit(0 if len(records)==len(names) and all(x['exit_code']==0 for x in records) else 1)
