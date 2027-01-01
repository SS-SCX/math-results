#include <iostream>
#include <string>
#include <utility>
#include <vector>
#include <algorithm>
#include <cstddef>
using namespace std;
using S=string;
using I=S::size_type;

// The end of the first Dyck prime, and start of the last.
I close(const S& x){
  ptrdiff_t h=0;
  I i=0;
  do{h+=x[i++]=='1'?1:-1;}while(h);
  return i-1;
}
I last(const S& x){
  ptrdiff_t h=0;
  I i=x.size();
  do{h+=x[--i]=='0'?1:-1;}while(h);
  return i;
}
S unrotate(const S& x){
  I i=last(x);
  return '1'+x.substr(0,i)+'0'+x.substr(i+1,x.size()-i-2);
}

// Linear-time least cyclic rotation.
I least(const vector<I>& a){
  I L=a.size(),i=0,j=1,k=0;
  while(i<L&&j<L&&k<L){
    I u=a[(i+k)%L],v=a[(j+k)%L];
    if(u==v){++k;continue;}
    if(u>v){i+=k+1;if(i==j)++i;}
    else{j+=k+1;if(i==j)++j;}
    k=0;
  }
  return min(i,j);
}

// Find the smallest nonleaf side, breaking ties by the whole contour.
bool chosen(const S& x){
  I L=x.size(),N=L/2+1;
  if(x.compare(0,3,"110")!=0 || close(x)>L/2)return false;
  vector<I> a(L),opens;
  for(I i=0;i<L;++i){
    if(x[i]=='1')opens.push_back(i);
    else{
      I j=opens.back();opens.pop_back();
      a[j]=(i-j+1)/2;a[i]=N-a[j];
    }
  }
  for(I& d:a)if(d==1)d=N;
  I k=least(a);
  for(I i=0;i<L;++i)if(a[i]!=a[(k+i)%L])return false;
  return true;
}

S flip(S x,I i){x[i]=x[i]=='0'?'1':'0';return x;}
S successor(const S& w){
  I L=w.size(),k=0;
  ptrdiff_t h=0,m=0;
  for(char c:w)h+=c=='1'?1:-1;
  bool b=h>0;
  h=0;
  for(I j=0;j<L;){
    h+=w[j++]=='1'?1:-1;
    if(h<m || (b && h==m)){m=h;k=j;}
  }
  I s=(k+b)%L;
  S x=w.substr(s)+w.substr(0,s);
  x.pop_back();

  // Recover the possible selected pull from its shifted nut.
  if((s==0&&!b)||s==1||s==2||(s==3&&b)){
    S t=x;
    for(I j=0;j<s;++j)t=unrotate(t);
    if(s==0 && t.compare(0,3,"101")==0)swap(t[1],t[2]);
    if(chosen(t)){
      S y=t+'0',v=flip(y,close(t)),z=flip(flip(y,1),2);
      S q=flip(z,1),u=flip(flip(v,1),2),r=flip(u,2);
      if(w==y)return q;
      if(w==z)return u;
      if(w==v)return r;
      // Exactly the four internal reversed edges of the short arc.
      if((s==1&&!b)||s==2||(s==3&&b))
        return flip(w,(s+(b?last(x):L-1))%L);
    }
  }
  return flip(w,(s+(b?L-1:close(x)))%L);
}
int main(){
  I n;
  if(!(cin>>n)||n==0)return 1;
  S a,w;
  for(I j=0;j<n;++j)a+="10";
  a+='0';w=a;
  do{
    cout<<w<<'\n';
    w=successor(w);
  }while(w!=a);
}
