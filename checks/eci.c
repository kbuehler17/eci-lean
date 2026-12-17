// Max even-cycle-intersecting family in S_n (Lindzey arXiv 2601.12613).
// F is ECI if for all distinct s,t in F, s^{-1}t has a cycle of even length.
// WLOG id in F (left translation); search max clique among perms with an even cycle.
// Exact branch and bound (Tomita MCQ style, greedy colouring bound), bitsets.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#define MAXV 5040
#define W ((MAXV+63)/64)
int n, N; int P[MAXV][8];
int nv; int vid[MAXV]; uint64_t adj[MAXV][W]; int words;
int best=0; int bestset[MAXV]; int cur[MAXV]; long long nodes=0;
static int haseven(const int*p){int seen[8]={0};for(int i=0;i<n;i++)if(!seen[i]){int l=0,j=i;while(!seen[j]){seen[j]=1;j=p[j];l++;}if(l%2==0)return 1;}return 0;}
static void gen(int k,int*a,int*used){if(k==n){memcpy(P[N++],a,sizeof(int)*8);return;}for(int v=0;v<n;v++)if(!used[v]){used[v]=1;a[k]=v;gen(k+1,a,used);used[v]=0;}}
static int pc(const uint64_t*s){int c=0;for(int i=0;i<words;i++)c+=__builtin_popcountll(s[i]);return c;}
static void expand(uint64_t*cand,int depth){
  nodes++;
  int cnt=pc(cand); if(cnt==0){ if(depth>best){best=depth;memcpy(bestset,cur,sizeof(int)*depth);fprintf(stderr,"best %d (clique+id=%d) nodes %lld\n",depth,depth+1,nodes);} return;}
  // greedy colouring
  int order[MAXV], col[MAXV], m=0;
  uint64_t U[W], Q[W]; memcpy(U,cand,8*words);
  int c=0;
  while(pc(U)){ c++; memcpy(Q,U,8*words);
    for(int w=0;w<words;w++) while(Q[w]){int b=__builtin_ctzll(Q[w]);int v=w*64+b;
      U[w]&=~(1ULL<<b); for(int x=0;x<words;x++)Q[x]&=~adj[v][x]; Q[w]&=~(1ULL<<b);
      order[m]=v;col[m]=c;m++;}
  }
  for(int i=m-1;i>=0;i--){
    if(depth+col[i]<=best) return;
    int v=order[i]; cur[depth]=v;
    uint64_t nc[W]; for(int x=0;x<words;x++)nc[x]=cand[x]&adj[v][x];
    expand(nc,depth+1);
    cand[v/64]&=~(1ULL<<(v%64));
  }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); int lb=argc>2?atoi(argv[2]):0; // lb: known clique size incl id, prune to beat it
  int a[8],used[8]={0}; gen(0,a,used);
  int idx[MAXV]; nv=0;
  for(int i=0;i<N;i++) if(haseven(P[i])){idx[nv]=i;nv++;}
  words=(nv+63)/64;
  for(int i=0;i<nv;i++)for(int j=0;j<nv;j++)if(i!=j){
    int *s=P[idx[i]],*t=P[idx[j]]; int si[8],q[8]; for(int k=0;k<n;k++)si[s[k]]=k; for(int k=0;k<n;k++)q[k]=si[t[k]];
    if(haseven(q)) adj[i][j/64]|=1ULL<<(j%64);}
  fprintf(stderr,"n=%d N=%d candidates=%d\n",n,N,nv);
  // vertex order: as generated (colouring handles bound)
  if(lb>0) best=lb-1;
  uint64_t cand[W]; memset(cand,0,sizeof cand); for(int i=0;i<nv;i++)cand[i/64]|=1ULL<<(i%64);
  clock_t t0=clock(); expand(cand,0);
  printf("n=%d max ECI family size = %d (nodes %lld, %.1fs)%s\n",n,best+1,nodes,(double)(clock()-t0)/CLOCKS_PER_SEC, lb>0?" [lb mode: if equals lb, nothing larger]":"");
  printf("family: id");
  for(int i=0;i<best && lb==0;i++){printf(" ");for(int k=0;k<n;k++)printf("%d",P[idx[bestset[i]]][k]);} printf("\n");
}
