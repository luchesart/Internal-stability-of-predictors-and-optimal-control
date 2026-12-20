"""Replay the MIACE price comparisons using exact rational row residuals.
The default input is the adjacent Lean/Extension source directory.
Only trial coordinates are read. The Lean proof scripts are never executed.
"""
from fractions import Fraction as Q
from pathlib import Path
from zipfile import ZipFile
import re
import sys

def require(test, label):
    if not test:
        raise ValueError(f'Certificate failed at {label}')

def trials(path):
    pat = r'WidthPrice(?:J|Ceiling|Early)\d+\.lean$'
    if path.is_dir():
        files = {f.name: f.read_text(encoding="utf-8") for f in path.glob('*.lean') if re.fullmatch(pat, f.name)}
    else:
        with ZipFile(path) as z:
            files = {Path(f).name: z.read(f).decode() for f in z.namelist() if re.fullmatch(pat, Path(f).name)}
    t = {1: [0,D,D]}
    for name, txt in files.items():
        for k,x,block in re.findall(r'apply single \(k:=(\d+)\) (\d+) \d+ \[([\d,\s]+)\]',txt):
            t[int(k)+1] = [0,int(x),*map(int,block.split(',')),D]
    for j in (99,100,174,175,476,477,478):
        txt = files[f'WidthPriceJ{j}.lean']
        first = re.search(r'Segment lo hi 0 0 (\d+)',txt).group(1)
        sublists = re.findall(r'apply block \[([\d,\s]+)\]',txt)
        t[j] = [0,int(first),*(int(s) for block in sublists for s in block.split(',')),D]
    return t

def interval(j,t):
    require(len(t)==j+2 and t[0]==0 and t[-2:]==[D,D] and t==sorted(t) and all(0<=x<=D for x in t),j)
    # 12 D^3 times each unscaled trial excess price b_i - 1/12.
    r = [3*D*D*x + 3*D*x*x - 2*x**3 - a**3 + (D-z)**3 - 3*D**3
         for a,x,z in zip(t,t[1:],t[2:])]
    return Q(min(r),12*D**3), Q(max(r),12*D**3)

def pi2(n):
    v = 4*sum(Q((-1)**k,(2*k+1)*b**(2*k+1)) for k in range(n) for b in (2,3))
    return v*v/32

D = 10**40
if __name__ == '__main__':
    source = (Path(sys.argv[1]) if len(sys.argv) > 1
              else Path(__file__).resolve().parents[1] / 'Lean' / 'Extension')
    if source.is_dir() and (source / 'Extension').is_dir():
        source = source / 'Extension'
    data = trials(source)
    index = [*range(1,176),476,477,478]
    price = {j:interval(j,data[j]) for j in index}
    low,high = ({j:j*j*price[j][i] for j in index} for i in [0,1])
    # Lower and upper bounds from alternating arctan series at 1/2 and 1/3.
    require(max(high[j] for j in range(1,175)) < Q(30842513,10**8)
            < pi2(24) < pi2(25) < Q(30842514,10**8) < low[175], 'first excess')
    require(max(high[476], high[478]) < low[477], 'local maximum')
    require(price[99][1] < Q(313550,10**10) and Q(307329,10**10) < price[100][0], 'price separators')
    for j in range(2,99):
        sep = Q(308425*10**10//(100*(100*j+18)**2)-2,10**10)
        require(price[j][1]<sep, j)
    for j,digits in [(174,308424077334),(175,308430631324),(476,308852486318),
                     (477,308852487313),(478,308852486448)]:
        require(2*digits-1<2*10**12*low[j]<=2*10**12*high[j]<2*digits+1, j)
        print(f'{j}: j^2 M_j rounds to 0.{digits:012d}')
    print(f'Passed {len(index)} price tests, {sum(index)} exact cubic rows.')
    print('The spline comparison requires the separate K_j certificates.')
