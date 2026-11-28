// Explicit four-band null-ideal extension; independent full-table checks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
struct Band{int l,r,start;};
struct Layer{int a,b,l,r,start,copy;};
struct E{int kind,idx,row,col;}; // 0 group, 1 zero, 2 band, 3 layer
vector<E> es={{0,0,0,0},{0,1,0,0},{0,2,0,0},{1,0,0,0}};
vector<Band> bs;vector<Layer> ls;
void band(int l,int r){int b=bs.size(),start=es.size();bs.push_back({l,r,start});for(int i=0;i<l;i++)for(int j=0;j<r;j++)es.push_back({2,b,i,j});}
void layer(int a,int b,int l,int r,int copy){int s=ls.size(),start=es.size();ls.push_back({a,b,l,r,start,copy});for(int i=0;i<l;i++)for(int j=0;j<r;j++)es.push_back({3,s,i,j});}
int be(int i,int r,int c){return bs[i].start+r*bs[i].r+c;}
int le(int i,int r,int c){return ls[i].start+r*ls[i].r+c;}
int shift(int i,int g){return 3*(i/3)+(i%3+g)%3;}
int colOrbit(E a){return a.idx==0?a.col/3:a.col;}
int rowOrbit(E a){return a.idx==3?a.row/3:a.row;}
struct Table{
 int n,kstart; vector<int> t; vector<vector<bool>> L,R,J;vector<int> jc;
 map<tuple<int,int,int,int>,int> W;
 Table(int copy,int ks):n(es.size()),kstart(ks),t(n*n),L(n,vector<bool>(n)),R(L),J(L),jc(n,-1){
  map<pair<int,int>,int> slot;
  for(int i=0;i<(int)ls.size();i++)if(ls[i].copy==copy){auto c=ls[i];int j=slot[{c.a,c.b}]++;int cols=c.b==3?bs[c.b].l/3:bs[c.b].l;int rows=c.a==0?bs[c.a].r/3:bs[c.a].r;assert(j<cols*rows);W[{c.a,c.b,j/cols,j%cols}]=i;}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){int a=product(i,j);t[i*n+j]=a;R[i][a]=true;L[j][a]=true;}
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(L[a][b])for(int c=0;c<n;c++)if(R[b][c])J[a][c]=true;
  for(int i=0;i<n;i++){jc[i]=i;for(int j=0;j<i;j++)if(J[i]==J[j]){jc[i]=jc[j];break;}}
 }
 int mul(int a,int b)const{return t[a*n+b];}
 int product(int i,int j)const{
  E a=es[i],b=es[j];if(a.kind==1||b.kind==1)return 3;
  if(a.kind==0&&b.kind==0)return (i+j)%3;
  if(a.kind==0){if(b.kind==2&&b.idx==3)return be(3,shift(b.row,i),b.col);return j;}
  if(b.kind==0){if(a.kind==2&&a.idx==0)return be(0,a.row,shift(a.col,j));return i;}
  if(a.kind==3&&b.kind==3)return 3;
  if(a.kind==2&&b.kind==3){auto c=ls[b.idx];return a.idx==c.a?le(b.idx,a.row%c.l,b.col):3;}
  if(a.kind==3&&b.kind==2){auto c=ls[a.idx];return b.idx==c.b?le(a.idx,a.row,b.col%c.r):3;}
  assert(a.kind==2&&b.kind==2);
  if(a.idx==b.idx)return be(a.idx,a.row,b.col);
  auto it=W.find({a.idx,b.idx,colOrbit(a),rowOrbit(b)});if(it==W.end())return 3;
  auto c=ls[it->second];return le(it->second,a.row%c.l,b.col%c.r);
 }
 bool inK(int i)const{return i==3||i>=kstart;}
 bool strictAbove(int a,int c)const{return J[a][c]&&!J[c][a];}
 int classCount(int a,const vector<vector<bool>>& v)const{return count(v.begin(),v.end(),v[a]);}
 int stab(int c,bool left)const{
  int best=-1;
  for(int i=0;i<n;i++)if((left?mul(i,c):mul(c,i))==c){if(best<0 || strictAbove(best,i))best=i;}
  assert(best>=0);
  for(int i=0;i<n;i++)if((left?mul(i,c):mul(c,i))==c)assert(J[i][best]);
  return jc[best];
 }
 vector<int> verify(int copy){
  for(int i=0;i<n;i++){assert(mul(0,i)==i&&mul(i,0)==i);for(int j=0;j<n;j++)for(int k=0;k<n;k++)assert(mul(mul(i,j),k)==mul(i,mul(j,k)));}
  for(int i=0;i<n;i++)if(!inK(i)){bool found=false;for(int j=0;j<n;j++)if(j!=i)for(int k=0;k<n;k++)if(k!=i&&mul(j,k)==i)found=true;assert(found);}
  for(auto b:bs)for(int x=b.start;x<b.start+b.l*b.r;x++){assert(classCount(x,L)==b.l&&classCount(x,R)==b.r);assert(jc[x]==b.start);}
  vector<int> present;
  for(int a=0;a<(int)ls.size();a++){auto b=ls[a];bool has=false;
   for(int c=b.start;c<b.start+b.l*b.r;c++){
    assert(jc[c]==b.start&&classCount(c,L)==b.l&&classCount(c,R)==b.r);
    for(int i=0;i<n;i++)assert(mul(mul(c,i),c)!=c); // nonregular
    assert(stab(c,true)==bs[b.a].start&&stab(c,false)==bs[b.b].start);
    bool seen=false;
    for(int i=0;i<n;i++)if(strictAbove(i,c)){
     if(R[i][c]){bool ok=false;for(int r=b.start;r<b.start+b.l*b.r;r++)ok|=mul(i,r)==c;assert(ok);}
     if(L[i][c]){bool ok=false;for(int r=b.start;r<b.start+b.l*b.r;r++)ok|=mul(r,i)==c;assert(ok);}
     for(int j=0;j<n;j++)if(strictAbove(j,c)&&mul(i,j)==c){assert(!inK(i)&&!inK(j));seen=true;}
    }
    assert(seen==(b.copy==copy));has|=seen;
   }
   if(has)present.push_back(a);
  }
  return present;
 }
};
int main(int argc,char**){
 bool balanced=argc>1;
 band(1,12);band(10,9);band(9,10);band(balanced?21:12,1);int ks=es.size();
 for(int c=0;c<2;c++){for(int s:{2,3,4,6,8,9}){layer(0,1,1,s,c);layer(2,3,s,1,c);}layer(1,3,10,1,c);layer(0,2,1,10,c);}
 if(balanced){for(auto [s,c]:vector<pair<int,int>>{{1,5},{3,36},{8,20}})for(int i=0;i<c;i++)layer(1,3,s,1,0);for(auto [s,c]:vector<pair<int,int>>{{2,26},{4,8},{6,18},{9,9}})for(int i=0;i<c;i++)layer(1,3,s,1,1);}
 Table A(0,ks),B(1,ks);auto pa=A.verify(0),pb=B.verify(1);assert(pa.size()==(balanced?75:14)&&pb.size()==pa.size());
 assert(A.L==B.L&&A.R==B.R&&A.J==B.J&&A.jc==B.jc);
 vector<int> sa,sb;for(int a:pa)sa.push_back(ls[a].l*ls[a].r);for(int a:pb)sb.push_back(ls[a].l*ls[a].r);sort(sa.begin(),sa.end());sort(sb.begin(),sb.end());if(!balanced)assert(sa==sb);
 int ea=0,eb=0;for(int i=0;i<(int)ls.size();i++)if(ls[i].l*ls[i].r==1){ea+=ls[i].copy!=0;eb+=ls[i].copy!=1;}assert(ea==0&&eb==(balanced?5:0));
 auto countE=[](const Table& T){vector<bool> disp(T.n);for(int i=0;i<T.n;i++)for(int j=0;j<T.n;j++){int a=T.mul(i,j);if(a!=i&&a!=j)disp[a]=true;}return count(disp.begin(),disp.end(),false);};
 assert(countE(A)==ea&&countE(B)==eb);
 int diffs=0;for(int i=0;i<A.n;i++)for(int j=0;j<A.n;j++){
  int x=A.mul(i,j),y=B.mul(i,j);assert((A.inK(x)?3:x)==(B.inK(y)?3:y));if(A.inK(i)||A.inK(j))assert(x==y);
  if(x!=y){++diffs;for(int k=3;k<A.n;k++)assert(!(A.J[k][i]&&A.J[k][j]));}
 }
 cout<<"PASS n="<<A.n<<" k="<<A.n-ks+1<<" layers="<<ls.size()<<" present_per_table="<<pa.size()<<" triples="<<2LL*A.n*A.n*A.n<<" changed_cells="<<diffs<<" exterior_disp="<<ks-1<<" layer_elements_checked="<<2*(A.n-ks)<<" E="<<ea<<","<<eb<<"\n";
}
