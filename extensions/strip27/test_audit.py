"""Small mutation tests for the geometry layer. Originals are never edited."""
from copy import deepcopy
import json
from geometry import BoardAudit,ROOT,load_roots

def main():
    s=json.loads((ROOT/'plans.json').read_text('utf8'))
    data={key:load_roots(key) for key in s['batches']}
    def reject(tag,action,fragment):
        try:
            action()
        except ValueError as ex:
            if fragment in str(ex):
                print('PASS rejected',tag)
                return
            raise
        raise RuntimeError('mutation accepted: '+tag)
    a=BoardAudit(data)
    v=next(p for p in s['T27']if p['line']==[[9,13]])
    if a.leaf(v,True)!=[8,66,1]:raise RuntimeError('worked example')
    bad=deepcopy(v)
    bad['pieces'][1]=bad['pieces'][0]
    reject('duplicated physical region',lambda:a.leaf(bad,True),'overlap')
    bad=deepcopy(v)
    bad['line'][0][1]=bad['line'][0][0]
    reject('white overwrites black',lambda:a.leaf(bad,True),'bad move')
    short=[p for p in s['T27']if p['line']!=[[6,1],[21,14]]]
    reject('missing later visit to the lower end',lambda:a.strip(short),'incomplete second')
    short=[p for p in s['T27']if p['line']!=[[9,13]]]
    reject('missing reflected openings',lambda:a.strip(short),'missing openings')
    bad=deepcopy(s['cap13'][0])
    bad['pieces'][1]=['cap',13,0,False]
    reject('circular citation of the same cap',lambda:a.leaf(bad),'circular')
    short=[p for p in s['cap13']if p['line'][0][0]!=10]
    reject('omitted initial cap move',lambda:a.cap13(short),'not covered')
    altered=deepcopy(data)
    # In the example with B9 and W13, remove just the {19,beta} obligation.
    f=altered['e4b9i0'][0]
    f.remove((1<<40)|(1<<3))
    reject('unprotected diagonal 4,9,14,19',lambda:BoardAudit(altered).leaf(v,True),'uncovered target')
if __name__=='__main__':main()

