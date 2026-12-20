#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
using U=unsigned long;
vector<int> p;
int leg[43][43],full[43],s;
int main(){
 for(int i=2;i<=191;i++){
  int j=2;while(i%j)j++;
  if(i==j)p.push_back(i);
 }
 int prod=1;
 for(int i=2;i<43;i++){
  int q=p[i];
  for(int j=0;j<43;j++){
   int v=1;for(int h=0;h<(q-1)/2;h++)v=v*p[j]%q;
   leg[i][j]=v==1?1:v==0?0:-1;
  }
  full[i]=((q%3)==1?1:-1); // (-3/q)
 }
 for(s=2;s<=43;s++){
  prod=prod*p[s-1]%8; // R_s/2
  for(int i=2;i<43;i++)if(i!=s-1)full[i]*=leg[i][s-1];
  if(s<24)continue;
  int count=0;
  for(int a=2;a<s;a++)for(int b=a+1;b<s;b++)for(int c=b+1;c<s;c++)
  for(int d=c+1;d<s;d++)for(int e=d+1;e<s;e++){
   U E=U(p[a])*p[b]*p[c]*p[d]*p[e];
   if(prod*E%8!=5)continue;
   int I[]={a,b,c,d,e};bool good=true;
   for(int i:I){
    int v=full[i];for(int j:I)if(j!=i)v*=leg[i][j];
    if(v!=1){good=false;break;}
   }
   if(good){cout<<s<<' '<<E<<'\n';count++;}
  }
  cerr<<s<<' '<<count<<'\n';
 }
}
