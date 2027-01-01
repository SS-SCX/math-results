#include <cassert>
#include <sstream>
#include <queue>
#include <map>
#include "instrument.inc"
long long ct=0,sig=0;
void walk(int k,int bal,string a){
 if(k){walk(k-1,bal+1,a+"1");}
 if(bal){walk(k,bal-1,a+"0");}
 if(k||bal)return;
 vector<vector<int>> g(n+1);
 int r=0;vector<int>v{0};
 for(char t:a){
  if(t=='1'){
   g[v.back()].push_back(++r);g[r].push_back(v.back());v.push_back(r);
  }else v.pop_back();
 }
 vector<pair<int,int>> cc;
 for(int i=0;i<=n;i++){
  queue<int>q;q.push(i);vector<int>d(n+1,-1);d[i]=0;
  while(q.size()){
   int u=q.front();q.pop();
   for(int w:g[u])if(d[w]<0)d[w]=d[u]+1,q.push(w);
  }
  cc.emplace_back(accumulate(d.begin(),d.end(),0),i);
 }
 sort(cc.begin(),cc.end());int j=cc[0].second;
 if(cc[1].first==cc[0].first&&g[j].size()>g[cc[1].second].size())j=cc[1].second;
 int s=((cc[0].first-2*n+g[j].size())%2)?-1:1;
 assert(F(a,true)==s);sig+=s;ct++;
}
int main(){
 map<string,int>cases;
 for(n=1;n<=300;n++){
  A="";sw.clear();init();
  assert(gcd(got,L)==1);
  if(n<=12){ct=sig=0;walk(n,0,"");assert((sig%L+L)%L==sh());cout<<n<<" "<<ct<<" "<<sig<<" "<<sh()<<" "<<got<<endl;}
  if(sw.empty()){cases["unit"]++;continue;}
  auto old=sw;
  long long diff=0;
  for(auto [a,y,z]:old){
   sw.clear();
   bool fwd=ad(y)==a;
   assert(fwd||ad(a)==y);
   sw=old;
   if(!fwd)assert(ad(a)==z);
   else assert(ad(z)==a);
   auto delta=(D(y).second-D(z).second)*(fwd?1:-1);
   diff+=delta;
   cases[abs(delta)==1||abs(delta)==L-1?"1":abs(delta)==2||abs(delta)==L-2?"2":"divisor"]++;
  }
  assert((sh()+diff+3*L)%L==got);
 }
 for(auto [x,y]:cases)cout<<x<<" "<<y<<endl;
}
