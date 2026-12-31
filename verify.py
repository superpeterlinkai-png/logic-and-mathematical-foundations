"""Check standalone modules and their local imports and inventory the named Lean theorems."""
from pathlib import Path
import csv, json, subprocess, sys, os, re
from concurrent.futures import ThreadPoolExecutor
ROOT=Path(__file__).resolve().parent
SRC=ROOT/'src'
NOTES=ROOT/'docs'/'notes'
OUT=ROOT/'results'
OUT.mkdir(exist_ok=True)
T=ROOT/'.build'/'checked'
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
    for line in code.splitlines():
        if re.match(r'^\s*(?:@\[.*?\]\s+)?(?:private\s+)?(?:theorem|lemma)\s+',line) and not re.match(r'^(?:private )?theorem\s+',line):
            raise ValueError(('unindexed declaration', f.name, line))
    names=inventory(code)
    (T/f.name).write_text(code+'\n'+'\n'.join('#print axioms '+n for _,n in names)+'\n',encoding='utf8')
    log=lean(f.name)
    axs=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",log,re.M)
    if len(axs)!=len(names): raise ValueError((f.name,len(axs),len(names),log[:500]))
    rows=[]
    for (line,n),(n2,ax) in zip(names,axs):
        if not n2.endswith(n): raise ValueError((n,n2))
        ax=' '.join(ax.split())
        if ax and set(ax.split(', '))-{'Classical.choice','propext','Quot.sound'}: raise ValueError((n,ax))
        rows.append((f.name,line,n,ax))
    print(f.name,len(rows),flush=True)
    return rows


def smoke():
    records={}
    for name,expected in [
            ('Tableau',['(4, 28)','false']+['true']*6+['[true]','[false, true]','[false]']),
            ('Coverage',['(true, true, true, false)']),
            ('Preparation',['(false, 2663)','(true, 3483)','(true, 3377)','(false, 3079)',
                            '(4, 64, 268)','4']),
            ('Parser',['some (2, true)','(1081, 2162)','(16, true)','(false, 10)','true','true']),
            ('LocalCost',['(28, 10944)','some (true, 13582)',
                          '((true, 50), (false, 7488), false, 7570)','((false, 481), true, 481)',
                          'some (true, true, false)','some ((false, 44), (false, 4), true, 8)','(73, 73)']),
            ('Knowledge',['(true, true)','false',
                          '[(false, false, true), (false, true, false), (true, false, false), (true, true, true)]',
                          '(true, false)','[false, false]']),
            ('Fine',['false','true','false','false','true','false','true','false']),
            ('Breakpoint',['true','false','(true, 65)','(false, 33)']),
            ('TwoColumn',['[(2226, 2, 1, 2, 8078, true), (7440, 2, 1, 2, 31224, true), (14020, 2, 1, 2, 60860, true)]']),
            ('Sharp',['(9, 2, 1, 633)','(3, 2, 1, 580)','(1, 1, 1, 564)',
                      '(2, 1, 1, 10)','(2, 2, 1, 28)','1024']),
            ('Tape',['[(0, 4343, 4579), (1, 4396, 4641), (8, 4767, 5075), (80, 8583, 9539)]']),
            ('Lasso',['(true, false, false, true)','(false, true, true, false, false)','(18, 10, 555, true, 0, true, 1835)']),
            ('SearchEngine',['true','true']),
            ('FrontPrint',['true','(85, true)','(81, true)','(241, true)','(67, true)','(833, true)','(2401, true)']),
            ('FrontSize',['(1338, 8994, 2056, 15021, 9122, 15021, 24227, 3403)']),
            ('Front',['125','[false, false, false, false, false, false, false, false, false, true, true, true, true]',
                      'true','true','true','true']),
            ('SourceMasks',['(true, true, true)', '[true, true, true, true, true, true, true, true, true]',
                            '[[6, 7], [1, 5, 8], [6], [5]]']),
            ('Retain',['(true, some false, some true)','(true, some true, some true)',
                       '(true, some false, some true)','(true, some true, some false)',
                       '(true, some false, some false)','(true, some true, some true)',
                       '(true, some false, some true)','(true, some true, some true)',
                       '(true, some false, none)','some false','some false','some true','some false']),
            ('ExpSpace',['(true, true, true, false)',
                         '(false, false, true, false)',
                         '(false, false, true, false)',
                         '(false, false, false, false)',
                         '(false, true, true, false)',
                         '[false, false, false, false]',
                         '(true, true, true, true)',
                         '(true, true, true, false)',
                         '(true, true)']),
            ('HistorySpectrum',[
                '[some 0, some 1, some 2, none, some 4, some 6, none, some 7, some 9, some 10, some 11, none, some 12, some 14]',
                '[(2, 3, 2), (3, 4, 4), (4, 6, 5), (5, 7, 7), (8, 11, 10), (16, 20, 19)]',
                '[(2, 2, 1), (4, 2, 2), (7, 2, 3), (8, 2, 3), (12, 2, 4), (13, 2, 4), (21, 2, 5)]',
                '[3, 6, 11, 20, 37, 70]',
                '[none, some [7, 7], some [10, 10], none, some [12, 12]]',
                '[(6, 4, 3, 4), (11, 6, 4, 8), (20, 10, 5, 16), (37, 18, 6, 32)]',
                '[3, 5, 6, 8, 9, 10, 11, 13, 14]',
                '[4, 7, 12, 21, 38]',
                '[(6, 3), (6, 3), (6, 3), (6, 3)]']),
            ('UniversalBoundaries',[
                '[(1, 3, 2, 2), (1, 3, 2, 2), (1, 3, 2, 2), (1, 3, 2, 2), (1, 3, 2, 2), (1, 3, 2, 2)]',
                '[(1, 1, 1, 0), (2, 3, 2, 1), (3, 5, 2, 2), (4, 7, 2, 3), (5, 9, 2, 4)]',
                '[(1, 1, 1, 1), (1, 2, 2, 1), (1, 3, 2, 1), (1, 4, 2, 2)]',
                'true','[3, 13, 33, 63, 103]']),
            ('Conservation',[
                'some (true, false)','some (false, false)','some (true, true)',
                'some (true, true)','none','[some 0, some 1, some 0]',
                '[true, true, false, true]','some [([false], [false]), ([true], [true])]']),
            ('S5Degree',['[(1, 2, 1, 1, 1), (2, 2, 1, 2, 2), (3, 2, 1, 3, 3), (5, 2, 1, 5, 5), (10, 2, 1, 10, 10)]',
                         '1','2']),
            ('Fidelity',['(true, false, false)',
                         '([3], 4, 4)',
                         '(true, true, false)',
                         '([2], [(false, false), (true, true)])',
                         '[(false, true), (true, false)]',
                         '([3], [])']),
            ('Machine',['(true, some false, some true, some true, none, none)',
                        '(true, some true, some false, some true, none, none)',
                        '(true, some false, some false, some false, none, none)',
                        '(true, some false, none, none, none, none)',
                        '(true, some true, none, some false, none, none)',
                        '(true, some true, none)','(true, some false, none)','(true, some false, none)',
                        'some (true, 0, none, some true, none)',
                        'some (true, 4, some true, some true, none)'])]:
        note_name='Front' if name in ('FrontSize','FrontPrint') else name
        note=(NOTES/(note_name+'.md')).read_text(encoding='utf8')
        if name in ('FrontSize','FrontPrint'):
            note=note.split('```lean\n')[1 if name=='FrontPrint' else 2]
        sample=note.split('```lean\n')[-1].split('```')[0]
        if name=='LocalCost':
            sample='\n'.join(re.findall(r'```lean\n(.*?)```',note,re.S))
        imports={'HistorySpectrum':'SingleTest','SearchEngine':'SearchResult','FrontPrint':'FrontPolyMachine','FrontSize':'FrontComplete',
                 'Fidelity':'FidelityTrials','Conservation':'ConservativeHistorySynthesis',
                 'Coverage':'Examples','Retain':'RetainReduction','Machine':'MachineEval','Tape':'TapeTests',
                 'Lasso':'LassoExamples','SourceMasks':'SourceExamples','Front':'FrontGenerate',
                 'Breakpoint':'BreakpointExamples','TwoColumn':'TwoColumnSharp'}
        if not sample.startswith('import '+imports.get(name,name)+'\n'): raise ValueError(name)
        if name=='Tableau':
            sample+='\n#eval run (holders ()) p\n'
            expected.append('true')
        file='Trial'+name+'.lean'
        (T/file).write_text(sample,encoding='utf8')
        result=run('lean','-DwarningAsError=true',file).strip().splitlines()
        if expected!=result: raise ValueError((name,expected,result))
        print(name,'passed',len(result),'runtime checks',flush=True)
        records[name]=result
    (OUT/'runtime.json').write_text(json.dumps(records,indent=2)+'\n',encoding='utf8',newline='\n')
if __name__=="__main__":
    v=run('lean','--version').strip()
    if 'version 4.8.0,' not in v: raise ValueError(v)
    print(v)
    files=sorted(SRC.glob('*.lean'))
    if not files: raise FileNotFoundError(f'No Lean modules in {SRC}')
    with ThreadPoolExecutor(max_workers=3) as ex:
        by_name={f.stem:f for f in files}
        deps={name:[i for line in f.read_text(encoding='utf8').splitlines()
                    if line.startswith('import ') for i in line.split()[1:]]
              for name,f in by_name.items()}
        rows=[]; built=set()
        while len(built)<len(files):
            ready=[k for k in by_name if k not in built and set(deps[k])<=built]
            if not ready:
                raise ValueError(('Missing or cyclic imports',set(by_name)-built))
            for chunk in ex.map(local,[by_name[k] for k in ready]):
                rows.extend(chunk)
            built.update(ready)
        rows.sort()
        (OUT/'imports.json').write_text(json.dumps(deps,indent=2)+'\n',encoding='utf8',newline='\n')
    print(run(sys.executable,'-B',str(SRC/'transversals.py')).strip())
    print(run(sys.executable,'-B',str(SRC/'separate.py')).strip())
    for script in ('rank_check.py','temporal_check.py','s5_check.py'):
        print(run(sys.executable,'-B',str(SRC/script)).strip())
    smoke()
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
