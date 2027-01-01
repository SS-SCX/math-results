from pathlib import Path
s=Path('iso.cpp').read_text()
assert s.isascii() and len(s)<=4000
print('C++ ASCII bytes',len(s))
p=s.index('int main()')
t=s[:p]+'I got;void init(){'+s[s.index('L=2*n+1;',p):s.index('I r=1;while(s*r',p)]+'got=s;}'
Path('instrument.inc').write_text(t)

