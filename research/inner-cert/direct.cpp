// Arithmetic cross-check of the direct ceiling predicate. Input from cubic-cost/newrows.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <cassert>
using Z = mpz_class;
int main(){
  Z f,F,d,B;
  mpz_fac_ui(f.get_mpz_t(),191);
  mpz_pow_ui(F.get_mpz_t(),f.get_mpz_t(),8);
  std::vector<int> primes;
  for(int p=5;p<=191;++p){int j=2;while(p%j) ++j;if(j==p) primes.push_back(p);}
  int period,xb,yb,count,sol,valid,budget;
  long bases=0, small=0, external=0, excess=0, fails=0;
  while(std::cin>>d>>period>>xb>>yb>>B>>count>>sol>>valid>>budget){
    if(!sol)continue;
    ++bases;
    Z x=sqrt(d*B*B+1), a=x, b=B;
    assert(x*x==d*B*B+1 && x%2==1);
    for(int i=1;i<=96;++i){
      Z m=a/2;
      if(m<=25632980991UL)++small;
      else{
        Z N=m*(m+1),C=N/gcd(N,F);
        if(C>1 && gcd(C,f)==1)++external;
        else{
          int w=0;
          for(int p:primes)w+=N%p==0;
          if(w>5)++excess;
          else{++fails;std::cerr<<d<<" "<<i<<" "<<w<<"\n";}
        }
      }
      Z next=a*x+d*b*B;
      b=a*B+b*x;
      a=next;
    }
  }
  std::cout<<"bases small external excess fails\n"<<bases<<" "<<small<<" "<<external<<" "<<excess<<" "<<fails<<"\n";
  assert(bases==13572 && small+external+excess==96*bases && !fails);
}
