#include <algorithm>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
int n,L,num,orbits,ties,pulls;
vector<int> nxt;
vector<bool> special,seen;
set<string> visited;
int id(const string& x){return stoi(x,nullptr,2);}
int split(const string& x){
 int h=0,j=0;do{h+=(x[j++]=='1'?1:-1);}while(h);return j;
}
string reroot(string x){
 int j=split(x);return x.substr(1,j-2)+"1"+x.substr(j)+"0";
}
bool movable(const string& x){return x.substr(0,3)=="110"&&split(x)<=n+1;}
// Reparse every rerooting. Use only the first Dyck factor to get the side size.
int symbol(string x){
 int d=split(x)/2;
 return d==1?n+1:d;
}
void process(string x){
 if(visited.count(x))return;
 ++orbits;vector<string> roots;vector<int> a;
 do{visited.insert(x);roots.push_back(x);a.push_back(symbol(x));x=reroot(x);}while(x!=roots.front());
 if(int(a.size())<2*n)++ties;
 vector<int> best=a;string chosen=roots.front();
 for(int i=1;i<(int)a.size();i++){
   rotate(a.begin(),a.begin()+1,a.end());assert(a!=best);
   if(a<best){best=a;chosen=roots[i];}
 }
 for(auto y:roots){
   string z=reroot(y)+"1",u=y+"0",v=y+"1";
   for(int s=0;s<L;s++){
     rotate(z.begin(),z.end()-1,z.end());
     int lo=id(u),hi=id(v);
     assert(nxt[lo]==-1&&nxt[hi]==-1);
     nxt[lo]=id(z);nxt[hi]=lo;num+=2;
     rotate(u.begin(),u.end()-1,u.end());rotate(v.begin(),v.end()-1,v.end());
   }
 }
 if(!movable(chosen))return;
 ++pulls;
 string y=chosen+"0",z=y;swap(z[1],z[2]);
 vector<int> p{id(y)};for(int i=1;i<=6;i++)p.push_back(nxt[p.back()]);
 p.push_back(id(z)); // target cycle may not be constructed yet
 p.push_back(id("111"+z.substr(3)));
 for(int e:p){assert(!special[e]);special[e]=true;}
 for(int i=5;i>=2;i--)nxt[p[i]]=p[i-1];
 nxt[p[0]]=p[8];nxt[p[1]]=p[6];
 // defer target splice until all cycles have been generated
 extern vector<pair<int,int>> todo;todo.emplace_back(p[7],p[5]);
}
vector<pair<int,int>> todo;
void generate(string x,int h){
 if((int)x.size()==2*n){assert(!h);process(x);return;}
 if(int(x.size())+h<2*n)generate(x+"1",h+1);
 if(h)generate(x+"0",h-1);
}
int main(int argc,char** argv){
 assert(argc==2);n=stoi(argv[1]);assert(n>=1&&n<=12);L=2*n+1;
 nxt.assign(1<<L,-1);special.resize(1<<L);seen.resize(1<<L);
 generate("",0);assert(orbits==pulls+1);
 for(auto [z,v]:todo){assert(nxt[z]==(z|(1<<(L-2))));nxt[z]=v;}
 int prev=-1,first=-1,cnt=0;string w;
 while(cin>>w){
   assert(int(w.size())==L&&w.find_first_not_of("01")==string::npos);
   int e=id(w),c=__builtin_popcount(unsigned(e));assert(c==n||c==n+1);
   assert(!seen[e]);seen[e]=true;
   if(prev<0)first=e;
   else{assert(nxt[prev]==e);assert(__builtin_popcount(unsigned(e^prev))==1);}
   prev=e;++cnt;
 }
 long long expected=1;
 for(int j=1;j<=n;j++)expected=expected*(L+1-j)/j;
 assert(cnt==num&&cnt==2*expected&&nxt[prev]==first&&__builtin_popcount(unsigned(first^prev))==1);
 cout<<n<<" words "<<cnt<<" trees "<<orbits<<" shorter_orbits "<<ties<<" pulls "<<pulls<<" OK\n";
}
