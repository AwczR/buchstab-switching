import sys,json
for l in sys.stdin:
  if l.startswith('{'):
    d=json.loads(l); print(d['L1'],d['Lam'],d['th'],d['yf'],d['tlo'],round(d['net'],5),'sw',round(d['sw'],4),'half',round(d['half'],4),'rem',round(d['rem'],5),'err',round(d['err'],5),'mg',round(d['margin'],3),d['nbad'])
  else: print(l.strip()[:300])
