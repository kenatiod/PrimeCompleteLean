// Generate positive odd-X witnesses only. Parameters and caps are supplied by cubic-cost.
#include <gmpxx.h>
#include <vector>
#include <cmath>
#include <iostream>
#include <cassert>
using Z=mpz_class;
using U=unsigned long;
struct Task { U d; Z cap; };
int main() {
 std::vector<Task> tasks;
 U d,bits,ybits,period,even,sol,ok,trials;
 Z cap;
 while(std::cin>>d>>period>>bits>>ybits>>cap>>even>>sol>>ok>>trials){
   assert(tasks.empty()||tasks.back().d<d);
   tasks.push_back({d,cap});
 }
 assert(!tasks.empty());
 #pragma omp parallel for schedule(static,16) ordered
 for(size_t i=0;i<tasks.size();++i){
   auto &t=tasks[i];
   U d=t.d,r=std::sqrt(d),b=0,c=1,a=r,l=0;
   assert(r*r<d&&d<(r+1)*(r+1));
   Z x=1,y=0,g=0,h=1;
   do{
     mpz_addmul_ui(g.get_mpz_t(),x.get_mpz_t(),a);
     mpz_addmul_ui(h.get_mpz_t(),y.get_mpz_t(),a);
     swap(g,x);swap(h,y);++l;
     b=c*a-b;c=(d-b*b)/c;a=(r+b)/c;
   }while(c!=1);
   if(l%2){y*=2*x;x=2*x*x+1;}
   if(mpz_even_p(x.get_mpz_t())){y*=2*x;x=2*x*x-1;}
   assert(x*x-d*y*y==1&&x>1&&y>0&&y%t.cap==0);
   #pragma omp ordered
   std::cout<<d<<" "<<x<<" "<<y<<" "<<t.cap<<"\n";
 }
}
