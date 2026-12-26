from pathlib import Path
import hashlib,json,sys,subprocess
P=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for row in (P/"MANIFEST.sha256").read_text().splitlines():
 h,n=row.split("  ",1);assert n not in seen and H((P/n).read_bytes())==h;seen.add(n)
assert seen=={q.name for q in P.iterdir()if q.is_file()and q.name!="MANIFEST.sha256"}
for script in ("verify-prior-cap22.py","verify-m25.py","verify-final.py"):
 subprocess.run([sys.executable,"-B",str(P/script)],check=True)
result=json.loads(subprocess.check_output([sys.executable,"-B",str(P/"independent-controls.py")]))
assert result==json.loads((P/"independent-arithmetic-receipt.json").read_text())
R=json.loads((P/"refined-envelope.json").read_text())
assert len(R["plane"])==50 and sum(x["exact"]for x in R["plane"])==36
assert json.loads((P/"plane-witnesses.json").read_text())=={str(x["m"]):x["witness"]for x in R["plane"]}
assert json.loads((P/"cube-witness.json").read_text())["size"]==104 and R["cube"]["upper"]==144
print("PASS independent cap22, 50 plane witnesses / 36 exact occupancies, m25 normal forms, cube104..144; no new Lean or asymptotic claim")
