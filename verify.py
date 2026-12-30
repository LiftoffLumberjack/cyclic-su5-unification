"""Run with python3 verify.py or point --physlib at the prepared pinned revision."""
import argparse, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parent
REV = 'b0285e50a1a074bc7e65040a1772118d915379a3'
URL = 'https://github.com/leanprover-community/physlib.git'
TARGETS = ['Physlib.Particles.SuperSymmetry.SU5.ChargeSpectrum.'+s for s in ['Map','ZMod']]
MODS = (ROOT/'modules.txt').read_text().split()
def require(ok, msg):
    if not ok:
        raise SystemExit(msg)
def run(path, *args, capture=False, env=None):
    return subprocess.run(args, cwd=path, text=True, env=env, check=True,
                          stdout=subprocess.PIPE if capture else None).stdout
def get(path,*args):
    return run(path,*args,capture=True).strip()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--physlib',type=Path,help='Reuse a prepared checkout with dependencies and both target modules built.')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='cyclic-su5-') as temp:
        tmp=Path(temp).resolve()
        src=args.physlib.resolve() if args.physlib else tmp/'dependency'
        if not args.physlib:
            src.mkdir()
            run(src,'git','init','-q')
            run(src,'git','remote','add','origin',URL)
            run(src,'git','fetch','--depth=1','origin',REV)
            run(src,'git','checkout','--detach','-q',REV)
        require(get(src,'git','rev-parse','HEAD')==REV,'Physlib revision mismatch')
        print('Physlib', REV,flush=True)
        pins=json.loads((ROOT/'upstream.json').read_text())
        for f,h in pins.items():
            require(hashlib.sha256((src/f).read_bytes()).hexdigest()==h, 'Changed upstream input '+f)
        print('Verified upstream source and configuration files',len(pins),flush=True)
        version=get(src,'lean','--version')
        print(version,flush=True)
        require('version 4.37.1,' in version and '6be762c4573d467cf3159beda61a8e74cc269a36' in version, 'Use official Lean 4.37.1')
        if not args.physlib:
            # Limit Git traffic to the exact upstream revisions recorded in the pinned manifest.
            for package in json.loads((src/'lake-manifest.json').read_text())['packages']:
                entry=src/'.lake'/'packages'/package['name']
                entry.mkdir(parents=True)
                run(entry,'git','init','-q')
                run(entry,'git','remote','add','origin',package['url'])
                run(entry,'git','fetch','--depth=1','-q','origin',package['rev'])
                run(entry,'git','checkout','-q','--detach',package['rev'])
            run(src,'lake','exe','cache','get',*(ROOT/'mathlib.txt').read_text().split())
            run(src,'lake','build',*TARGETS)
        lp=get(src,'lake','env','printenv','LEAN_PATH')
        libs=[str((src/part).resolve()) for part in lp.split(os.pathsep) if part]
        env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(tmp)]+libs), LEAN_NUM_THREADS='2')
        lean=Path(get(src,'lean','--print-prefix'))/'bin'
        for dep in json.loads((src/'lake-manifest.json').read_text())['packages']:
            entry=src/'.lake'/'packages'/dep['name']
            require(get(entry,'git','rev-parse','HEAD')==dep['rev'],'Mismatched '+dep['name'])
            if dep['name']=='mathlib': print('Mathlib',dep['rev'],flush=True)
        for mod in MODS+['Audit']:
            f=mod+'.lean'
            source=(ROOT/'lean'/f).read_text()
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler)\b',source), 'Review proof in '+f)
            (tmp/f).write_text(source)
            print('Checking',f,hashlib.sha256((tmp/f).read_bytes()).hexdigest(),flush=True)
            if mod!='Audit':
                run(tmp,lean/'lean','-j1','-DwarningAsError=true','-o',mod+'.olean',f,env=env)
                continue
            res=subprocess.run([lean/'lean','-j1','-DwarningAsError=true',f],cwd=tmp,env=env,text=True,stdout=subprocess.PIPE)
            print(res.stdout,flush=True)
            res.check_returncode()
            names=re.findall(r'^#print axioms (.*)$',source,re.M)
            found=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",res.stdout)
            require(sorted(names)==sorted(k for k,_ in found),'Incomplete dependency report')
            for name,ax in found:
                require(set(re.findall(r'[^,\s]+',ax))<={'Classical.choice','Quot.sound','propext'},name+' depends on '+ax)
            print('Public lemma dependency reports verified',len(found),flush=True)
        print('Replaying project declarations against their imports',flush=True)
        run(tmp,lean/'leanchecker','--verbose',*MODS,env=env)
        print('Verified',len(MODS),'proof modules. Kernel replay succeeded.',flush=True)
if __name__=='__main__':
    main()
