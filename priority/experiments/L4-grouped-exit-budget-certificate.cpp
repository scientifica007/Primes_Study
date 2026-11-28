// Exact rational interval certificate for the joint two-plan bound in study 22.
// Integer upper rounding to multiples of 1/K; no floating point or monoid enumeration.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I=__int128_t;
using N=int64_t;
constexpr N D=1LL<<20, K=1000000000LL, gamma=25800000LL; // 0.0258
constexpr I D2=I(D)*D;
struct Box{std::array<N,4> l,h;int depth;};
N ceilrat(I a,I b){assert(a>=0 && b>0);return N((a+b-1)/b);}
N sc(I a,I b){return ceilrat(a*K,b);}
// Max of A*t-B*t^2 on real interval [l,h], with t in grid units.
// Return ceil of the scaled maximum divided by den. All used quadratics
// are nonnegative on the feasible box (otherwise 0 is a safe upper bound).
N quad(N A,N B,N l,N h,I den){
 if(I(A)<I(2)*B*l) return sc(std::max<I>(0,I(A)*l-I(B)*l*l),den);
 if(I(A)>I(2)*B*h) return sc(std::max<I>(0,I(A)*h-I(B)*h*h),den);
 return sc(I(A)*A,I(4)*B*den);
}
N graph(N x,N y,N w,N t){
 N p=std::max(x,y); I xy=I(x)*y;
 N g=std::max(sc(I(t)*w,10*D2),sc(xy+I(w)*p,10*D2));
 const int cn[]={0,1,2,3,3,5,5,15,5},cd[]={1,2,3,4,5,6,7,16,6};
 for(int j=0;j<9;++j){
  int d=j+1, den=10+d;
  I n=I(cn[j])*xy*den+I(cd[j])*w*std::max<I>(I(p)*den,I(10)*t);
  g=std::max(g,sc(n,I(10)*cd[j]*den*D2));
 }
 return g;
}
// C=9, alpha=2/5. Q_u/90 and I_u respectively.
N Q(N x,N ylow,N ulo,N uhi){
 return std::min(sc(I(x)*uhi,90*D2),quad(5*(D-ylow),4,ulo,uhi,1350*D2));
}
N in(N x,N ylow,N ulo,N uhi){
 return std::min({sc(I(x)*uhi,9*D2),quad(5*(x+4*(D-ylow)),16,ulo,uhi,405*D2),quad(15*x+5*(D-ylow),4,ulo,uhi,270*D2)});
}
// Prove min(a+b*z,d+c*z)/(1+z)^2 <= gamma for z>=0, c>=b.
// a,d,b,gamma have units 1/K. On each line's interval the difference
// from gamma(1+z)^2 is concave quadratic; test endpoint and any vertex.
bool vert(N A,N B){I p=I(B)-2*gamma;return I(4)*gamma*(I(A)-gamma)+p*p<=0;}
bool at(N A,N B,N n,N den){return (I(A)-gamma)*den*den+(I(B)-2*gamma)*n*den-I(gamma)*n*n<=0;}
bool density(N a,N d,N b,N c){
 assert(c>=b);
 if(c==b) {a=std::min(a,d);return a<=gamma && (b<=2*gamma || vert(a,b));}
 if(d>=a) return a<=gamma && (b<=2*gamma || vert(a,b));
 N n=a-d, den=c-b, slope=c; // switch at n/den
 if(d>gamma || !at(a,b,n,den) || !at(d,slope,n,den)) return false;
 if(slope>2*gamma && I(slope-2*gamma)*den<=I(2)*gamma*n && !vert(d,slope))return false;
 if(b>2*gamma && I(b-2*gamma)*den>=I(2)*gamma*n && !vert(a,b))return false;
 return true;
}
bool certify(Box const& b){
 auto l=b.l,h=b.h; N x=h[0],y=h[1],u=h[2],v=h[3];
 N r=D-l[0]-l[1],w=r-l[2]-l[3],t=std::min(D,x+y);
 N g0=graph(x,y,r,t),g1=graph(x,y,w,t);
 N q=Q(x,l[1],l[2],u)+Q(y,l[0],l[3],v);
 // Also use the raw bound and the two-mass lemma at C=9.
 q=std::min({q,sc(I(t)*r,90*D2),sc(1,576)}); // 10/(720*8)=1/576
 N a0=g0+q;
 N b0=g1+in(x,l[1],l[2],u)+in(y,l[0],l[3],v);
 N H=sc(I(u)*y+I(v)*x,10*D2);
 N bb=std::max(sc(t,20*I(D)),sc(I(9)*t+I(18)*D,640*I(D)));
 // Allocate ideal mass once: b*(z-lambda)+min(H,c*lambda+H/9).
 // All rounded coefficients are upper bounds and this expression is monotone in each.
 N c=sc(I(9)*std::max(x,y),10*I(D));
 N d=b0+ceilrat(H,9), a;
 if(c<=bb) return density(a0,d,bb,bb);
 a=std::min(a0,d+ceilrat(I(c-bb)*8*H,I(9)*c));
 return density(a,d,bb,c);
}
int main(){
 // symmetry (x,y,u,v)->(y,x,v,u), and simplex x+y+u+v<=1.
 std::vector<Box> st{{{0,0,0,0},{D,D,D,D},0}};
 uint64_t visited=0,accepted=0,excluded=0; int maxdepth=0;
 while(!st.empty()){
  Box b=st.back();st.pop_back();++visited;maxdepth=std::max(maxdepth,b.depth);
  b.l[0]=std::max(b.l[0],b.l[1]);b.h[1]=std::min(b.h[1],b.h[0]);
  N sum=0;for(N i:b.l)sum+=i;
  bool bad=sum>D;for(int i=0;i<4;++i){b.h[i]=std::min(b.h[i],D-(sum-b.l[i]));bad|=b.h[i]<b.l[i];}
  if(bad){++excluded;continue;}
  if(certify(b)){++accepted;continue;}
  int j=0;for(int i=1;i<4;++i)if(b.h[i]-b.l[i]>b.h[j]-b.l[j])j=i;
  if(b.h[j]-b.l[j]<=1){std::cerr<<"FAIL at grid resolution: ";for(int i=0;i<4;++i)std::cerr<<b.l[i]<<":"<<b.h[i]<<" ";std::cerr<<" visited="<<visited<<"\n";return 1;}
  N mid=(b.l[j]+b.h[j])/2;
  Box c=b;c.h[j]=mid;++c.depth;b.l[j]=mid;++b.depth;
  st.push_back(c);st.push_back(b);
  if(visited%1000000==0)std::cerr<<"visited="<<visited<<" pending="<<st.size()<<"\n";
 }
 assert(visited==2*(accepted+excluded)-1);
 std::cout<<"PASS visited="<<visited<<" accepted="<<accepted<<" excluded="<<excluded<<" depth="<<maxdepth<<" gamma="<<gamma<<"/"<<K<<" D="<<D<<"\n";
}
