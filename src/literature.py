"""Public bibliographic metadata only. Rebuild in a scratch directory by default.
This optional network search is intentionally independent of verify.py.
"""
from pathlib import Path
from urllib.request import urlopen,Request
from urllib.parse import urlencode
import json,time,re,collections,unicodedata

topics=[
    'discrete-time temporal deontic STIT',
    'single agent STIT axiomatization coalition',
    'STIT logics completeness superadditivity joint action',
    'temporal STIT logic satisfiability complexity',
    'synchronous perfect recall temporal epistemic satisfiability',
    'knowledge nesting depth synchronous perfect recall',
    'semijoin functions annotated relations',
    'semijoin algebra guarded fragment',
    'semiring provenance guarded logics support',
    'polynomial functions distributive lattice semirings meet',
    'natural order idempotent semiring polynomial function',
    'semiring database relational algebra support monus'
]
papers=['2510.22175','2603.00448','2501.16543','cs/0407007','cs/0208033','1907.03265']
root=Path(__file__).resolve().parents[1]/'.build'/'bibliography'
root.mkdir(parents=True,exist_ok=True)

def get(url):
    with urlopen(Request(url,headers={'User-Agent':'LogicLiteratureSurvey/1.0 (bibliographic metadata)'}),timeout=20) as f:
        return json.load(f)
def compact(s):
    return re.sub(r'\W+',' ',unicodedata.normalize('NFKC',s).lower()).strip()

def collect():
    meta=[]
    rows={}
    def query(name,url,mode):
        time.sleep(.45)
        try:
            data=get(url)
            if mode=='openalex':
                res=[(p.get('title') or '',p.get('publication_year'),p.get('doi') or p['id']) for p in data['results']]
            else:
                res=[((p.get('title') or [''])[0],p.get('published',{}).get('date-parts',[[None]])[0][0],p.get('URL')) for p in data['message']['items']]
            meta.append(dict(key=name,url=url,returned=len(res)))
            for title,y,loc in res:
                tag=compact(title)
                if not tag: continue
                row=rows.setdefault(tag,dict(title=title,year=y,url=loc,via=[]))
                if name not in row['via']:row['via'].append(name)
        except Exception as e:meta.append(dict(key=name,url=url,error=str(e)))
    for paper in papers:
        base='https://api.openalex.org/works/'
        try:
            item=get(base+'doi:10.48550/arXiv.'+paper)
            key=item['id'].split('/')[-1]
            query('cites:'+paper,base.rstrip('/')+'?'+urlencode({'filter':'cites:'+key,'per_page':100,'select':'id,title,publication_year,doi'}),'openalex')
        except Exception as e:meta.append(dict(key='cites:'+paper,url=base+'doi:10.48550/arXiv.'+paper,error=str(e)))
    for i,q in enumerate(topics):
        query('oa'+str(i),'https://api.openalex.org/works?'+urlencode({'search':q,'per_page':25,'select':'id,title,publication_year,doi'}),'openalex')
        query('cr'+str(i),'https://api.crossref.org/works?'+urlencode({'query.title':q,'rows':25,'select':'title,DOI,URL,published'}),'crossref')
    result={'topics':topics,'queries':meta,'records':list(rows.values())}
    (root/'raw.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    print(len(rows),'distinct normalized titles')
    print([(o['key'],o.get('returned',o.get('error'))) for o in meta])

def export():
    # Snapshot is separate from network search. Never overwrite it on a routine run.
    import csv
    result=json.loads((root/'raw.json').read_text(encoding='utf8'))
    records=result.pop('records')
    if any('error' in r for r in result['queries']): raise ValueError('Incomplete run')
    result['returns']=sum(q['returned'] for q in result['queries'])
    result['distinct_normalized_titles']=len(records)
    out=root.parent.parent/'results'
    out.mkdir(exist_ok=True)
    (out/'literature.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',
                                       encoding='utf8',newline='\n')
    def field(a):
        s=' '.join(str(a or '').split())
        if s.startswith(('=', '+', '-', '@')):s="'"+s
        return s
    with (out/'titles.csv').open('w',encoding='utf-8-sig',newline='') as f:
        w=csv.writer(f)
        w.writerow(['title','year','record','via'])
        for r in sorted(records,key=lambda x:compact(x['title'])):
            w.writerow([field(r[k]) for k in ('title','year','url')]+[' '.join(r['via'])])
    print(result['returns'],len(records))

if __name__=='__main__':
    import sys
    if sys.argv[1:]==['--export']:export()
    elif not sys.argv[1:]:collect()
    else:raise SystemExit('Run without arguments to collect or --export to save a snapshot')
