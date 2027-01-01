#include <iostream>
#include <cassert>
#include <string>
#include <vector>
using namespace std;
int main(int argc,char**argv){
  assert(argc==2);
  int n=stoi(argv[1]);assert(n>=1&&n<=12);
  int L=2*n+2,head=1<<(L-1);
  vector<bool> seen(1<<L);
  auto check=[&](int x,int y){
     int mask=x^y;
     assert((mask&head)&&__builtin_popcount((unsigned)mask)==2);
     int bit=mask^head;
     assert(bool(x&bit)!=bool(x&head));
  };
  string w;int prev=-1,first=-1,k=0;
  while(cin>>w){
    assert(int(w.size())==L && w.find_first_not_of("01")==string::npos);
    int v=stoi(w,nullptr,2);
    assert(__builtin_popcount((unsigned)v)==n+1);
    assert(!seen[v]);seen[v]=true;++k;
    if(prev==-1){
      first=v;assert(w==string(n+1,'1')+string(n+1,'0'));
    }else check(prev,v);
    prev=v;
  }
  long long expected=1;
  for(int j=1;j<=n+1;++j)expected=expected*(L+1-j)/j;
  assert(k==expected);
  check(prev,first);
  cout<<"n="<<n<<" length="<<L<<" combinations="<<k<<" all star swaps including closing edge OK\n";
}
