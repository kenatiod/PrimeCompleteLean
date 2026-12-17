#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
// Exact external research diagnostic; not a Lean certificate.
// Limits are inclusive; sieve allocation is about 4 bytes per integer.
using namespace std;
int main(int argc,char**argv) {
  int lim=argc>1?stoi(argv[1]):100000000;
  if(lim<5 || lim>1000000000) throw invalid_argument("limit must be in [5,1000000000]");
  int N=lim+100000;
  vector<int> gpf(N+1), primes; primes.reserve(N/15);
  for(int p=2;p<=N;p++)if(!gpf[p]){
    primes.push_back(p);
    for(int64_t j=p;j<=N;j+=p)gpf[j]=p;
  }
  if(primes.empty() || primes.back()<=lim) throw runtime_error("sieve does not reach a prime beyond limit");
  uint64_t tested=0,one=0,two=0,more=0,pc=0,cube=0,quad=0;
  int maxsteps=0, hardest=0,maxgap=0,firsttwofail=0;
  auto land=[](int n,int p){int rem=n%p;return rem? n+p-rem:n;};
  auto inspect=[&](int n,int q,int T){
    ++tested; maxgap=max(maxgap,q-n);
    int u=n+4, G=0;
    for(int j=n;j<=u;++j)G=max(G,gpf[j]);
    uint64_t d=q-n;
    if(300763ULL*d*d*d<=1000ULL*G)++cube;
    if(300763ULL*d*d*d<=4096ULL*G)++quad;
    int steps=1;
    while (G<T){
      int R=u;
      for(int p:primes){if(p>G)break; R=max(R,land(n,p));}
      if(R==u){++pc;cout<<"FIXED POINT "<<n<<' '<<u<<" gap-end="<<q<<" G="<<G<<" T="<<T<<endl;return;}
      for(int j=u+1;j<=R;++j)G=max(G,gpf[j]);
      u=R; ++steps;
    }
    if(steps==1)++one;
    else if(steps==2)++two;
    else {++more; if(!firsttwofail){firsttwofail=n;cout<<"first encountered >=3 steps: "<<n<<" q="<<q<<" steps="<<steps<<endl;}}
    if(steps>maxsteps){maxsteps=steps;hardest=n;cout<<"new max steps "<<steps<<" at "<<n<<" q="<<q<<endl;}
  };
  for(size_t i=1;i<primes.size();++i){
    int pprev=primes[i-1], q=primes[i];
    if(pprev>=lim)break;
    int cursor=min(q-5,lim);
    for(int p:primes){
      if(cursor<=pprev)break;
      int last=(q-1)/p*p;
      while(cursor>pprev && cursor>last){inspect(cursor,q,p);--cursor;}
    }
  }
  cout<<"limit="<<lim<<" starts="<<tested<<" first="<<one<<" second="<<two<<" more="<<more<<" fixed="<<pc
      <<" maxsteps="<<maxsteps<<" hardest="<<hardest<<" maxgap="<<maxgap
      <<" cube_test="<<cube<<" quad_test="<<quad<<endl;
}
