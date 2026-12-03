# Golden-section refinement of scan candidates in two independent setups.  python3 refine.py K field mu1 mu2 ...
import sys, os, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bianchi import *
K = sys.argv[1]; field = sys.argv[2]; cands = [float(x) for x in sys.argv[3:]]; t0 = time.time()
SA = Setup(K, 10, [0.52, 0.66]) if K == "i" else Setup(K, 9.5, [0.55, 0.72])
SB = Setup(K, 11, [0.48, 0.62]) if K == "i" else Setup(K, 10.5, [0.50, 0.68])
for c in cands:
    a = refine(SA, c, field=field); b = refine(SB, c, field=field)
    print(f"{field} {K} cand {c:.2f}: A mu={a[0]:.5f} smin={a[1]:.1e} next={a[2]:.2f} | B mu={b[0]:.5f} smin={b[1]:.1e} next={b[2]:.2f}  ({time.time()-t0:.0f}s)", flush=True)
