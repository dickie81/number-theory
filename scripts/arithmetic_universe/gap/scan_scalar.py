import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, time
from hejhal import *
S = Setup(8, 10, [0.42, 0.56]); t0 = time.time()
rs = np.arange(5.0, 9.0, 0.01); sm = []
for r in rs: sm.append(np.linalg.svd(scalar_V(S, r), compute_uv=False)[-1])
sm = np.array(sm); print("time", round(time.time() - t0, 1))
for i in range(1, len(rs) - 1):
    if sm[i] < sm[i - 1] and sm[i] < sm[i + 1] and sm[i] < 0.3 * np.median(sm): print(f"local min r={rs[i]:.2f} smin={sm[i]:.2e} (median {np.median(sm):.2e})")
