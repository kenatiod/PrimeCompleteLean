#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cassert>
#include <cmath>
#include <algorithm>
using namespace std;using U=unsigned long;using Z=mpz_class;
vector<U> primes,Ds;
void build(int i,int left,U d){
 if(d>1)Ds.push_back(d);
 for(int j=i;j<int(primes.size());j++){
 int cost=primes[j]>3;
 if(left<cost)break;
 build(j+1,left-cost,d*primes[j]);
 }
}
int main(int argc,char** argv){
 for(int i=2;i<=191;i++){int j=2;while(i%j)j++;if(i==j)primes.push_back(i);}
 build(0,4,1);
 U s,E;while(cin>>s>>E)for(U j:{1,2,3,6})Ds.push_back(j*E);
 sort(Ds.begin(),Ds.end());Ds.erase(unique(Ds.begin(),Ds.end()),Ds.end());
 assert(Ds.size()==609739);
 Z R=1;for(U p:primes)R*=p;
 cerr<<Ds.size()<<" parameters\n";
 unsigned long long steps=0; U longest=0;
 #pragma omp parallel for schedule(dynamic,64) reduction(+:steps) reduction(max:longest)
 for(int i=0;i<int(Ds.size());i++){
  U d=Ds[i],r=sqrt(d),b=0,c=1,a=r,l=0;
  assert(r*r<d && d<(r+1)*(r+1));
  Z x=1,y=0,g=0,h=1;
  do{
   mpz_addmul_ui(g.get_mpz_t(),x.get_mpz_t(),a);
   mpz_addmul_ui(h.get_mpz_t(),y.get_mpz_t(),a);
   swap(g,x);swap(h,y);l++;
   b=c*a-b;c=(d-b*b)/c;a=(r+b)/c;
  }while(c!=1);
  steps+=l;longest=max(longest,l);
  if(l%2){y*=2*x;x=2*x*x+1;}
  if(mpz_even_p(x.get_mpz_t())){y*=2*x;x=2*x*x-1;}
  assert(x*x-d*y*y==1 && x>1 && y>0 && y%2==0);
  Z rest=y,B=1,common=gcd(rest,R);
  while(common>1){B*=common;rest/=common;common=gcd(rest,common);}
  assert(y==B*rest && gcd(rest,R)==1);
  // An odd first coordinate forces the candidate denominator to be even.
  if(argc>1){
   if((i%2401==0) || d==87694492579UL || d==1288433077UL){
    Z inv; int success=mpz_invert(inv.get_mpz_t(),rest.get_mpz_t(),R.get_mpz_t());
    assert(success);
    #pragma omp critical
    cout<<d<<" "<<x<<" "<<y<<" "<<B<<" "<<rest<<" "<<inv<<"\n";
   }
   continue;
  }
  int base=0;for(U p:primes)if(p>3 && d%p==0)base++;
  vector<int> costs={base};
  vector<Z> divs={2};Z left=B/2;
  for(U p:primes){
   size_t size=divs.size(); Z power=1;
   while(left%p==0){
    left/=p;power*=p;
    for(size_t j=0;j<size;j++){
     divs.push_back(divs[j]*power);
     costs.push_back(costs[j]+int(p>3 && d%p!=0));
    }
   }
  }
  assert(left==1);
  int sol=0,valid=0;
  int bounded=0;
  for(size_t j=0;j<divs.size();j++){
   auto &z=divs[j];
   if(costs[j]<=5)bounded++;
   Z value=d*z*z+1;
   if(mpz_perfect_square_p(value.get_mpz_t())){
    Z root=sqrt(value);
    assert(root>=x);
    sol++;
    int cost=0;for(U p:primes)if(p>3 && (d%p==0 || z%p==0))cost++;
    if(cost<=5)valid++;
   }
  }
  assert(sol==(rest==1));
  #pragma omp critical
  cout<<d<<" "<<l<<" "<<mpz_sizeinbase(x.get_mpz_t(),2)<<" "<<mpz_sizeinbase(y.get_mpz_t(),2)<<" "<<B<<" "<<divs.size()<<" "<<sol<<" "<<valid<<" "<<bounded<<"\n";
 }
 cerr<<steps<<" steps "<<longest<<" longest\n";
}
