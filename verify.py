"""Check all standalone modules and inventory the named Lean theorems."""
from pathlib import Path
import csv, json, subprocess, sys, os, re
from concurrent.futures import ThreadPoolExecutor
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'results'
OUT.mkdir(exist_ok=True)
T=ROOT/'.build'/'verify'
T.mkdir(parents=True,exist_ok=True)
def run(*args):
    p=subprocess.run(args,env=dict(os.environ,LEAN_PATH=str(T)),cwd=T,text=True,encoding='utf8',
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode or 'sorryAx' in p.stdout or 'warning:' in p.stdout:
        raise RuntimeError(str(args)+'\n'+p.stdout[:2400])
    return p.stdout
def lean(file):
    return run('lean','-DwarningAsError=true','-o',file[:-5]+'.olean',file)

def inventory(code):
    ns=[]; result=[]
    for i,l in enumerate(code.splitlines(),1):
        if l.startswith('namespace '): ns.append(l.split()[1])
        if l.startswith('end ') and ns and l.split()[1]==ns[-1]: ns.pop()
        m=re.match(r'^(?:private )?theorem\s+([\w.]+)',l)
        if m: result.append((i,'.'.join(ns+[m.group(1)])))
    return result

def local(f):
    code=f.read_text(encoding='utf8')
    if re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe)\b',code): raise ValueError(f.name)
    names=inventory(code)
    (T/f.name).write_text(code+'\n'+'\n'.join('#print axioms '+n for _,n in names)+'\n',encoding='utf8')
    log=lean(f.name)
    axs=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",log,re.M)
    if len(axs)!=len(names): raise ValueError((f.name,log[:500]))
    rows=[]
    for (line,n),(n2,ax) in zip(names,axs):
        if not n2.endswith(n): raise ValueError((n,n2))
        ax=' '.join(ax.split())
        if ax and set(ax.split(', '))-{'Classical.choice','propext','Quot.sound'}: raise ValueError((n,ax))
        rows.append((f.name,line,n,ax))
    print(f.name,len(rows),flush=True)
    return rows


if __name__=="__main__":
    v=run('lean','--version').strip()
    if 'version 4.8.0,' not in v: raise ValueError(v)
    print(v)
    files=sorted(ROOT.glob('*.lean'))
    with ThreadPoolExecutor(max_workers=3) as ex:
        base=ROOT/'FourValued.lean'
        first=local(base)
        rows=sorted(first+sum(ex.map(local,[f for f in files if f!=base]),[]))
    print(run(sys.executable, str(ROOT/'transversals.py')).strip())
    print(run(sys.executable, str(ROOT/'separate.py')).strip())
    for script in ('rank_check.py','temporal_check.py'):
        print(run(sys.executable,'-B',str(ROOT/script)).strip())
    assert rows
    summary={'lean':'4.8.0','modules':len(files),'theorems':len(rows),
             'no_axioms':sum(not x[-1] for x in rows),
             'choice':sum('Classical.choice' in x[-1] for x in rows)}
    print(summary)
    with (OUT/'theorems.csv').open('w',encoding='utf-8-sig',newline='') as f:
        wr=csv.writer(f)
        wr.writerow(['file','line','declaration','kernel_axioms'])
        wr.writerows(rows)
    (OUT/'verification.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf8',newline='\n')
