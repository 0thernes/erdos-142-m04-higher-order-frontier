from pathlib import Path
import hashlib,json,subprocess,sys
D=Path(__file__).resolve().parent;seen=set()
for row in (D/'SHA256SUMS').read_text().splitlines():
 h,n=row.split('  ',1);assert n not in seen and (D/n).resolve().is_relative_to(D) and hashlib.sha256((D/n).read_bytes()).hexdigest()==h;seen.add(n)
assert seen=={q.name for q in D.iterdir()if q.is_file()and q.name!='SHA256SUMS'}
for s,n in [('primary-controls.py','primary-receipt.json'),('independent-controls.py','independent-receipt.json')]:assert json.loads(subprocess.check_output([sys.executable,'-B',str(D/s)]))==json.loads((D/n).read_bytes())
print('PASS exact general flat factors and clarified rank hypothesis; no fresh Lean or global claim.')
