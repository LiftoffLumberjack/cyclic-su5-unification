"""Cross-check manuscript rows, enumerated records, Lean statements and source hashes."""
from pathlib import Path
import hashlib,csv, re
root=Path(__file__).resolve().parent
def require(ok,msg):
    if not ok:raise SystemExit(msg)
tex=(root/'manuscript/Cyclic-SU5.tex').read_text()
table=tex.split(r'\label{tab:exception}',1)[1].split(r'\midrule',1)[1].split(r'\bottomrule',1)[0].strip().splitlines()
records=[]
with (root/'review/exceptions.csv').open() as f:
    for row in csv.DictReader(f):
        prefix=[row[k] for k in ('d','u','f','t','top','bottom')]
        op={'beta':r'$\beta$','Lambda W4':r'$\Lambda,W_4$'}[row['operators']]
        require(row['first_failure']=='5','Depth problem')
        records.append('&'.join(prefix+[op,row['W3_first_depth']])+r'\\')
require(table==records and len(records)==12,'Table differs from reconstructed rows')
defs=(root/'lean/Twelve.lean').read_text().split('def rows :',1)[1].split('def ok',1)[0]
lt=set(re.findall(r'\((\d+,\d+,\d+,\d+)\)',defs))
require(lt=={','.join(r.split('&')[:4]) for r in table},'Lean row mismatch')
log=(root/'evidence/lean.txt').read_text()
verified=dict(re.findall(r'^Checking (\S+\.lean) ([a-f0-9]{64})$',log,re.M))
files={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (root/'lean').glob('*.lean')}
require(verified==files and len(files)==31,'Logged Lean source hash mismatch')
require('Verified 30 proof modules. Kernel replay succeeded.' in log and 'dependency reports verified 179' in log,'Incomplete log')
print('Paper, CSV and Lean row lists agree. All 31 Lean source hashes match the logged replay.')
